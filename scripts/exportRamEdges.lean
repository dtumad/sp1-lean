import SP1Clean.Math.SP1Field
import BootR1CS
import SP1CleanTest.Alignment.Core.BootExecution
import Clean.Backends.Circom.R1CS
import ToClean.Backends.Circom.ProductWitness

/-! Export the same adjacent-byte verifier for both branches of the private-hint boot guest.
Expected change bits come from original Sail endpoint bytes. A compact native RAM image
exercises complete interval membership with empty and occupied private word slots. -/

open Lean Clean Backends.Circom SP1Clean Semantics Export.PrivateRamByte SP1CleanTest.Core.BootExecution

private abbrev EdgeCase := String × Bool × EdgeInput 8 SP1Field
private abbrev Case := String × Bool × CutInput 8 SP1Field

private def edgeAt (t : MemorySnapshot) (a b : Nat) : Edge SP1Field :=
  let query := fun k => populate t (Word.ofBitVec64 (BitVec.ofNat 64 k))
  ⟨query a,query b,if t.memory.read a = t.memory.read b then 0 else 1⟩

private def samples (hint : BitVec 8) : Option (List Case) := do
  let (_,target) ← claim.run? [[hint]]
  let t := target.sail.memorySnapshot
  let slots ← claim.image.memorySnapshot.openPatch? t 8
  let fields := slots.map FinalMemoryChange.encodeSlot
  let destination := 0x20000
  let boundary := edgeAt t (destination - 1) destination
  guard (boundary.changed == if hint == 0 then 0 else 1)
  let positive : List (String × Nat) := [("first",1),("public-code",0x10000),
    ("hint",destination),("after-hint",destination + 1),("public-output",0x30000),
    ("double-carry",2^32),("last",2^48-1)]
  let valid : List EdgeCase := positive.map fun (name,b) => (name,true,(fields,edgeAt t (b-1) b))
  let malformed : List EdgeCase := [
    ("opposite-flag",false,(fields,{boundary with changed := 1-boundary.changed})),
    ("nonboolean",false,(fields,{boundary with changed := 2})),
    ("claimed-byte",false,(fields,{boundary with after := {boundary.after with value := boundary.after.value + 1}})),
    ("unused-lane",false,(fields,{boundary with after :=
      {boundary.after with octets := boundary.after.octets.set 7 (boundary.after.octets[7]+1)}})),
    ("byte-alias",false,(fields,{boundary with after :=
      {boundary.after with octets := boundary.after.octets.set 0 256}})),
    ("address-alias",false,(fields,{boundary with after :=
      {boundary.after with address := #v[65536,1,0,0]}})),
    ("skip",false,(fields,edgeAt t (destination-2) destination)),
    ("reverse",false,(fields,edgeAt t destination (destination-1))),
    ("one-past",false,(fields,edgeAt t (2^48-1) (2^48))),
    ("wrap",false,(fields,edgeAt t (2^48-1) 0))]
  let missing : List EdgeCase := if hint == 0 then [] else
    [("erased-opening",false,(Vector.replicate 8 (FinalMemoryChange.encodeSlot none),boundary))]
  let ordinary : List Case := (valid ++ malformed ++ missing).map fun (name,ok,opening,e) =>
    (name,ok,(opening,⟨e.after.address,e.changed,e⟩))
  let start := populateCut (p := SP1Prime) t 0
  let stop := populateCut (p := SP1Prime) t (2^48)
  let ends : List Case := [
    ("zero-endpoint",true,(fields,start)),("exclusive-endpoint",true,(fields,stop)),
    ("zero-labeled-as-cut",false,(fields,{start with bit := 1})),
    ("exclusive-labeled-as-cut",false,(fields,{stop with bit := 1})),
    ("beyond-exclusive-endpoint",false,(fields,{stop with point := pointWord (2^48+1)})),
    ("unbound-candidate",false,(fields,⟨pointWord (destination+2),boundary.changed,boundary⟩))]
  return (ordinary ++ ends).map fun (name,ok,x) => (s!"hint-{hint.toNat}-{name}",ok,x)

private def endSamples (hint : BitVec 8) : Option (List (String × Bool × EndsInput 8 SP1Field)) := do
  let (_,target) ← claim.run? [[hint]]
  let t := target.sail.memorySnapshot
  let slots ← claim.image.memorySnapshot.openPatch? t 8
  let fields := slots.map FinalMemoryChange.encodeSlot
  let limit := 2^48
  let queries : List (String × Nat) := [("first",0),("last",limit-1),("code",0x10000),
    ("hint",0x20000),("after-hint",0x20001),("output",0x30000)]
  let valid ← queries.mapM fun (name,a) => do
    let row ← t.memory.intervalAt? limit a
    return (name,true,populateEnds (p := SP1Prime) t row)
  let firstRow ← t.memory.intervalAt? limit 0
  let first := populateEnds (p := SP1Prime) t firstRow
  let whole : MemoryInterval := ⟨0,limit,t.memory.read 0⟩
  guard (!(t.memory.intervals limit).contains whole)
  let cases := valid ++ [
    ("crosses-interior-cuts",true,populateEnds t whole),
    ("wrong-last",false,{first with last := Address.ofNat firstRow.upper}),
    ("wrong-value",false,{first with row := {first.row with value := first.row.value+1}}),
    ("noncanonical-upper",false,{populateEnds t whole with row := {whole.encode with upper := #v[0,0,65536,0]}}),
    ("wrong-start",false,populateEnds t ⟨1,firstRow.upper,t.memory.read 1⟩),
    ("wrong-stop",false,populateEnds t ⟨0,2,t.memory.read 0⟩),
    ("empty",false,populateEnds t ⟨0,0,t.memory.read 0⟩),
    ("reversed",false,populateEnds t ⟨0x30000,0x10000,t.memory.read 0x30000⟩)]
  return cases.map fun (name,ok,e) => (s!"hint-{hint.toNat}-{name}",ok,(fields,e))

/-- One public nonzero byte gives two source boundaries. The private slot either stays
empty or sets the highest byte of an aligned word, making its ninth candidate essential. -/
private def intervalSource : MemorySnapshot := {FinalMemoryChange.zeroSnapshot with memory := ⟨[(32,42)]⟩}

private def intervalTarget (hint : BitVec 8) : MemorySnapshot :=
  intervalSource.setWord (.ram (BitVec.ofNat 61 (0x2000/8))) ((hint.zeroExtend 64) <<< 56)

private def intervalSamples (hint : BitVec 8) :
    Option (List (String × Bool × Export.PrivateRamInterval.Input intervalSource 1 SP1Field)) := do
  let addr := 0x2000
  let limit := 2^48
  let t := intervalTarget hint
  let slots ← intervalSource.openPatch? t 1
  let queries : List (String × Nat) := [("start",0),("public-byte",32),("after-public",33),
    ("private-last-lane",addr+7),("following-word",addr+8),("last",limit-1)]
  let atRow := Export.PrivateRamInterval.populate (p := SP1Prime) intervalSource t slots
  let native := t.memory.intervals limit
  let positives ← queries.mapM fun (name,a) => do
    let r ← t.memory.intervalAt? limit a
    guard (native.contains r)
    return (name,true,atRow r)
  let forged : MemoryInterval := ⟨0,limit,0⟩
  guard (!(native.contains forged))
  let merged := atRow forged
  let hidden := populateExclusion (p := SP1Prime) t forged 0
  let genuine ← t.memory.intervalAt? limit 32
  let good := atRow genuine
  let redirect := populateExclusion (p := SP1Prime) t genuine 0
  let cases := positives ++ [
    ("merge-across-changes",false,merged),
    ("hide-all-changes",false,(merged.1,Vector.replicate _ hidden)),
    ("reroute-public-query",false,(good.1,good.2.setIfInBounds 0 redirect))]
  let extended : MemoryInterval := ⟨33,limit,0⟩
  guard (native.contains extended == (hint == 0))
  let extra := atRow extended
  let cases := cases ++ [("merge-across-private-edit",hint == 0,extra)]
  let cases := if hint == 0 then cases else cases ++ [
    ("hide-private-candidates",false,(extra.1,Vector.ofFn fun i =>
      if i.val < (Export.PrivateRamInterval.sourcePoints intervalSource).length then extra.2[i.val]
      else populateExclusion t extended 0)),
    ("reroute-exclusive-word-edge",false,(good.1,good.2.setIfInBounds (good.2.size-1) redirect))]
  return cases.map fun (name,ok,x) => (s!"word-{hint.toNat}-{name}",ok,x)

private def portSamples (hint : BitVec 8) :
    Option (List (String × Bool × Export.PrivateRamPort.Input intervalSource 1 SP1Field)) := do
  let addr := 0x2000
  let limit := 2^48
  let t := intervalTarget hint
  let slots ← intervalSource.openPatch? t 1
  let row ← t.memory.intervalAt? limit (addr+7)
  let cert := Export.PrivateRamInterval.populate (p := SP1Prime) intervalSource t slots row
  let physical : StaticTable.Entry MemoryIntervalRow SP1Field := ⟨row.encode,1⟩
  let forged : StaticTable.Entry MemoryIntervalRow SP1Field := ⟨(⟨0,limit,0⟩ : MemoryInterval).encode,7⟩
  let cases : List (String × Bool × Export.PrivateRamPort.Port SP1Field) := [
    ("positive",true,(physical,1)),("negative",true,(physical,-3)),
    ("disabled-arbitrary",true,(forged,0)),("ineligible",false,({physical with eligible := 0},-1)),
    ("funded-merged",false,({forged with eligible := 1},2)),
    ("wrong-byte",false,({physical with payload := {physical.payload with value := 256}},1))]
  let checked : List (String × Bool × Export.PrivateRamPort.Input intervalSource 1 SP1Field) ← cases.mapM fun (name,expected,e,w) => do
    guard (Export.PrivateFinalMemory.checkRamPort intervalSource (intervalSource.patch t) e w == expected)
    let selected := Export.PrivateRamPort.certificate? intervalSource t slots (e,w)
    guard (selected.isSome == expected)
    return (name,expected,(selected.getD cert,(e,w)))
  let other ← t.memory.intervalAt? limit 32
  guard (other != row)
  let wrong := Export.PrivateRamInterval.populate (p := SP1Prime) intervalSource t slots other
  let all : List (String × Bool × Export.PrivateRamPort.Input intervalSource 1 SP1Field) :=
    checked ++ [("substituted-certificate",false,(wrong,(physical,-3)))]
  return all.map fun (name,ok,x) =>
    (s!"word-{hint.toNat}-{name}",ok,x)

private abbrev SmallBatch := Export.BootRamPublications.Input intervalSource 0 1 4

private def batchSamples (hint : BitVec 8) : Option (List (String × Bool × SmallBatch SP1Field)) := do
  let t := intervalSource
  let slots ← t.openPatch? t 0
  let row ← t.memory.intervalAt? (2^48) (if hint == 0 then 32 else 33)
  let other ← t.memory.intervalAt? (2^48) 0
  guard (row != other)
  let r : StaticTable.Entry MemoryIntervalRow SP1Field := ⟨row.encode,1⟩
  let s : StaticTable.Entry MemoryIntervalRow SP1Field := ⟨other.encode,1⟩
  let inactive := {r with eligible := 0}
  let forged : StaticTable.Entry MemoryIntervalRow SP1Field := ⟨(⟨0,2^48,0⟩ : MemoryInterval).encode,1⟩
  let allOn := Vector.replicate 4 (1 : SP1Field)
  let cases : List (String × Bool × Export.BootRamPublications.Block 4 SP1Field) := [
    ("cancelling",true,(allOn,#v[(r,3),(r,-3),(inactive,0),(forged,0)])),
    ("repeated-signed",true,(allOn,#v[(r,3),(r,-1),(r,2),(r,-5)])),
    ("no-funded-rows",true,(allOn,#v[(inactive,0),(s,0),(r,0),(forged,0)])),
    ("too-many-distinct",false,(allOn,#v[(r,1),(r,-1),(s,2),(forged,0)])),
    ("cancelling-forgeries",false,(allOn,#v[(forged,1),(forged,-1),(r,0),(s,0)])),
    ("funded-ineligible",false,(allOn,#v[(inactive,-1),(r,0),(s,0),(forged,0)])),
    ("vacant",true,(#v[1,1,0,0],#v[(r,1),(r,-1),(forged,7),(inactive,-3)])),
    ("mask-hole",false,(#v[1,0,1,0],#v[(r,1),(r,1),(r,1),(r,1)]))]
  cases.mapM fun (name,accepted,b) => do
    let ps := Export.BootRamPublications.ports b
    let valid := ps.toList.all fun (e,w) => Export.PrivateFinalMemory.checkRamPort t [] e w
    let used := (b.1.toList.takeWhile (· == 1)).length
    let mask := b.1.toList == List.replicate used 1 ++ List.replicate (4 - used) 0
    guard ((mask && valid && (Export.PrivateRamPublications.requests ps).length ≤ 1) == accepted)
    let bank := Export.PrivateRamPublications.populate t t slots ps 1
    return (s!"row-{hint.toNat}-{name}",accepted,(bank,b))

private abbrev GuestPort := Export.PrivateRamPort.Input claim.image.memorySnapshot 8

private def guestPortSamples (hint : BitVec 8) : Option (List (String × Bool × GuestPort SP1Field)) := do
  let (_,target) ← claim.run? [[hint]]
  let s := claim.image.memorySnapshot
  let t := target.sail.memorySnapshot
  let slots ← s.openPatch? t 8
  let limit := 2^48
  let addr := 0x20000
  let row ← t.memory.intervalAt? limit addr
  guard (row.value == hint)
  let live : StaticTable.Entry MemoryIntervalRow SP1Field := ⟨row.encode,1⟩
  let weight : SP1Field := if hint == 0 then 1 else -2
  let cert ← Export.PrivateRamPort.certificate? s t slots (live,weight)
  let whole : MemoryInterval := ⟨0,limit,t.memory.read 0⟩
  let forged : StaticTable.Entry MemoryIntervalRow SP1Field := ⟨whole.encode,1⟩
  guard (!(Export.PrivateFinalMemory.checkRamPort s (s.patch t) forged weight))
  let bad := Export.PrivateRamInterval.populate (p := SP1Prime) s t slots whole
  let unused ← Export.PrivateRamPort.certificate? s t slots (forged,0)
  return [(s!"hint-{hint.toNat}-destination",true,(cert,(live,weight))),
    (s!"hint-{hint.toNat}-merged",false,(bad,(forged,weight))),
    (s!"hint-{hint.toNat}-unfunded",true,(unused,(forged,0)))]

private abbrev GuestTable := Export.BootRamPublications.Input claim.image.memorySnapshot 8 2 129

private def guestTableSamples (hint : BitVec 8) : Option (List (String × Bool × GuestTable SP1Field)) := do
  let some w := Export.BootExecution.compile? claim [[hint]] | none
  let t := w.target.sail.memorySnapshot
  let slots ← claim.image.memorySnapshot.openPatch? t 8
  let physical := Export.BootRamPublications.table w
  guard (physical.length == 128)
  let x := Export.BootRamPublications.populate w slots 2 129
  let b := x.2
  let ps := Export.BootRamPublications.ports b
  guard ((Export.PrivateRamPublications.requests ps).length == if hint == 0 then 1 else 2)
  let raw := Air.Flat.SlotEnsemble.encoded physical 129
  guard ((toElements (M := Export.BootRamPublications.Block 129) b).toList ==
    (toElements (M := Air.Flat.TableSlots.Input physical.component.width 129) raw).toList)
  let i ← ps.toList.findIdx? fun e => e.2 != 0
  let current ← b.2[i]?
  let forged := {current.1 with payload := (⟨0,2^48,t.memory.read 0⟩ : MemoryInterval).encode}
  guard (!(Export.PrivateFinalMemory.checkRamPort claim.image.memorySnapshot (claim.image.memorySnapshot.patch t) forged current.2))
  let mutate (index : Nat) (p : Export.PrivateRamPort.Port SP1Field) : GuestTable SP1Field :=
    (x.1,(b.1,b.2.setIfInBounds index p))
  let label := s!"hint-{hint.toNat}"
  return [(label++"-native",true,x),(label++"-forged-funded-row",false,mutate i (forged,current.2)),
    (label++"-forged-in-vacant-slot",true,mutate 128 (forged,7)),
    (label++"-activate-vacant-forgery",false,(x.1,(b.1.set 128 1,b.2.set 128 (forged,7))))]

private def ramCapacity : Export.BootProviders.RamCapacity := ⟨8,2,2⟩
private abbrev GuestProviders := Export.BootProviders.Input claim (Export.BootExecution.hintCapacity 2 8 4) ramCapacity

private def guestProviderSamples (hint : BitVec 8) : Option (List (String × Bool × GuestProviders SP1Field)) := do
  let some submission := Export.BootProviders.compile? claim 2 8 4 ramCapacity [[hint]] | none
  let h := submission.opening
  let bank := submission.bank
  let x := Export.BootProviders.input claim ramCapacity h bank
  guard ((Export.BootProviders.populate? claim {ramCapacity with ports := 0} h).isNone)
  guard ((Export.BootProviders.populate? claim {ramCapacity with intervals := 0} h).isNone)
  guard ((Export.BootProviders.populate? claim {ramCapacity with words := 0} h).isNone)
  let hints := x.hints
  let ps := x.ram.2
  let (entry,weight) := ps[0]
  guard (weight != 0)
  let falseRow := {entry with payload := (⟨0,2^48,0⟩ : MemoryInterval).encode}
  guard (!(Export.PrivateFinalMemory.checkRamPort claim.image.memorySnapshot h.endpoint.entries falseRow weight))
  let altered := ps.set 0 (entry,weight + 1)
  let sum := hints.fifo.2[0]
  let badHint := {hints with fifo := (hints.fifo.1,hints.fifo.2.set 0 (sum.set 0 (sum[0]+1)))}
  let indices := List.finRange 32
  let some live := indices.find? (fun i => x.registers[i.val].2 != 0) | none
  let some unused := indices.find? (fun i => x.registers[i.val].2 == 0) | none
  let wrongValue (i : Fin 32) := Id.run do
    let (word,signed) := x.registers[i.val]
    return x.registers.set i.val (word.set 0 (word[0]+1),signed)
  let (word,signed) := x.registers[live.val]
  let label := s!"hint-{hint.toNat}"
  return [(label++"-native",true,x),
    (label++"-false-ram-interval",false,{x with ram := (bank.ram,ps.set 0 (falseRow,weight))}),
    (label++"-false-hint-total",false,{x with hints := badHint}),
    (label++"-genuine-interval-unbalanced-weight",true,{x with ram := (bank.ram,altered)}),
    (label++"-false-funded-register",false,{x with registers := wrongValue live}),
    (label++"-false-unused-register",false,{x with registers := wrongValue unused}),
    (label++"-genuine-register-unbalanced-weight",true,{x with registers := x.registers.set live.val (word,signed+1)})]

private abbrev GuestRegisterBalance := Export.BootRegisterBalance.Joint claim (Export.BootExecution.hintCapacity 2 8 4) ramCapacity 32

private def registerBalanceSamples (hint : BitVec 8) : Option (List (String × Bool × GuestRegisterBalance SP1Field)) := do
  let submission ← Export.BootProviders.compile? claim 2 8 4 ramCapacity [[hint]]
  let h := submission.opening
  guard (h.registerReaderCells.length == 8)
  guard ((Export.BootRegisterBalance.joint? claim ramCapacity 7 h submission.bank).isNone)
  let x ← Export.BootRegisterBalance.joint? claim ramCapacity 32 h submission.bank
  let some live := (List.finRange 32).find? (fun i => x.2[i.val].2 != 0) | none
  let row := x.2[live.val]
  let record := row.1.record
  let wrong := {row.1 with record := {record with value := record.value.set 0 (record.value[0]+1)}}
  let some source := (List.finRange 32).find? (fun i => x.1.registers[i.val].2 != 0) | none
  let (word,weight) := x.1.registers[source.val]
  let unpaid := {x.1 with registers := x.1.registers.set source.val (word,weight+1)}
  let label := s!"hint-{hint.toNat}"
  return [(label++"-native",true,x),
    (label++"-wrong-provider-count",false,(unpaid,x.2)),
    (label++"-missing-pull",false,(x.1,x.2.set live.val (row.1,0))),
    (label++"-wrong-pulled-word",false,(x.1,x.2.set live.val (wrong,row.2))),
    (label++"-disabled-arbitrary-word",true,(x.1,x.2.set 8 (wrong,0))),
    (label++"-extra-genuine-pull",false,(x.1,x.2.set 8 row)),
    (label++"-reordered-pulls",true,(x.1,x.2.reverse))]

private abbrev GuestSnapshot := Export.BootSnapshotRelease.Input claim (Export.BootExecution.hintCapacity 2 8 4) ramCapacity 32 3

private def snapshotSamples (hint : BitVec 8) : Option (List (String × Bool × GuestSnapshot SP1Field)) := do
  let submission ← Export.BootProviders.compile? claim 2 8 4 ramCapacity [[hint]]
  let h := submission.opening
  guard (h.ramReaderCells.length ≤ 2)
  guard ((Export.BootSnapshotRelease.input? claim ramCapacity 32 (h.ramReaderCells.length-1) h submission.bank).isNone)
  let x ← Export.BootSnapshotRelease.input? claim ramCapacity 32 3 h submission.bank
  let provider := x.1.1
  let regs := x.1.2
  let reads := x.2
  let lane ← (List.finRange 24).find? fun i => reads[i.val].2 != 0
  let (msg,weight) := reads[lane.val]
  let (entry,count) := provider.ram.2[0]
  guard (count != 0)
  let wrong := {provider with ram := (provider.ram.1,provider.ram.2.set 0 (entry,count+1))}
  let (word,regWeight) := provider.registers[0]
  let both := {wrong with registers := wrong.registers.set 0 (word,regWeight-1)}
  let label := s!"hint-{hint.toNat}"
  return [(label++"-native",true,x),
    (label++"-unpaid-ram-publication",false,((wrong,regs),reads)),
    (label++"-opposite-register-and-ram-errors",false,((both,regs),reads)),
    (label++"-missing-byte-lane",false,(x.1,reads.set lane.val (msg,0))),
    (label++"-wrong-interval-tag",false,(x.1,reads.set lane.val ({msg with eligible := 0},weight))),
    (label++"-reordered-readers",true,((provider,regs.reverse),reads.reverse))]

private abbrev GuestReaders := Export.BootReaderRelease.Input claim (Export.BootExecution.hintCapacity 2 8 4) ramCapacity 32 3

/-- Change a single physical column. The circuit recomputes its outgoing channel fields. -/
private def changeReaderCell {width cap : Nat} (block : Air.Flat.TableSlots.Input width cap SP1Field)
    (choose : Fin cap → Bool) (column : Expression SP1Field) : Option (Air.Flat.TableSlots.Input width cap SP1Field) := do
  let .var v := column | none
  let i ← (List.finRange cap).find? choose
  if h : v.index < width then
    let row := block.2[i.val]
    return (block.1,block.2.set i.val (row.set v.index (row[v.index]+1)))
  else none

private def activeRow {width cap : Nat} (block : Air.Flat.TableSlots.Input width cap SP1Field)
    (flag : Expression SP1Field) (i : Fin cap) : Bool :=
  match flag with
  | .var v => block.1[i.val] == 1 && block.2[i.val][v.index]? == some 1
  | _ => false

/-- Copy a complete active row into a vacant slot without changing the outer occupancy. -/
private def copyIntoVacancy {width cap : Nat} (block : Air.Flat.TableSlots.Input width cap SP1Field)
    (flag : Expression SP1Field) : Option (Air.Flat.TableSlots.Input width cap SP1Field) := do
  let live ← (List.finRange cap).find? (activeRow block flag)
  let vacant ← (List.finRange cap).find? fun i => block.1[i] == 0
  return (block.1,block.2.set vacant.val block.2[live.val])

private def readerSamples (hint : BitVec 8) : Option (List (String × Bool × GuestReaders SP1Field)) := do
  let submission ← Export.BootProviders.compile? claim 2 8 4 ramCapacity [[hint]]
  let x ← Export.BootReaderRelease.input? claim ramCapacity 32 3 submission.opening submission.bank
  let (regs,ram) := x.2
  let rv : Var FinalRegisterCheck.RowInput SP1Field := varFromOffset FinalRegisterCheck.RowInput 0
  let mv : Var FinalRamCheck.RowInput SP1Field := varFromOffset FinalRamCheck.RowInput 0
  let badReg ← changeReaderCell regs (activeRow regs rv.2) rv.1.record.addr1
  let wrongRegisterPull ← changeReaderCell regs (activeRow regs rv.2) rv.1.record.value[0]
  let badRam ← changeReaderCell ram (activeRow ram mv.2) mv.1.record.value[0]
  let .var enabled := mv.2 | none
  let source ← (List.finRange 3).find? (activeRow ram mv.2)
  let disabled := ram.2[source.val].setIfInBounds enabled.index 0
  let missingRamPulls := (ram.1,ram.2.set source.val disabled)
  let copiedRegisters ← copyIntoVacancy regs rv.2
  let copiedRam ← copyIntoVacancy ram mv.2
  guard (regs.1[0] == 1 && regs.1[1] == 1)
  let hole := (regs.1.set 0 0,regs.2)
  let label := s!"hint-{hint.toNat}"
  return [(label++"-native",true,x),
    (label++"-register-address-limb",false,(x.1,badReg,ram)),
    (label++"-register-pulled-word",false,(x.1,wrongRegisterPull,ram)),
    (label++"-ram-word-limb",false,(x.1,regs,badRam)),
    (label++"-disable-paid-ram-reader",false,(x.1,regs,missingRamPulls)),
    (label++"-register-mask-hole",false,(x.1,hole,ram)),
    (label++"-active-rows-in-vacant-slots",true,(x.1,copiedRegisters,copiedRam))]

/-- Public capacities for this guest's 25 ordinary instruction blocks. -/
private def instructionCapacity : InstructionChipId → Nat
  | .addi => 16
  | .uType => 4
  | _ => 1

private abbrev GuestInstructions :=
  Air.Flat.TableRegistry.Input Export.BootInstructionRows.component instructionCapacity InstructionChipId.all

private def forgeSelector (rows : List (Array SP1Field)) (flag : Expression SP1Field) : Option (List (Array SP1Field)) := do
  let .var v := flag | none
  let i ← rows.findIdx? (fun row => row[v.index]? == some 1)
  let row ← rows[i]?
  return rows.set i (row.setIfInBounds v.index 2)

private def instructionSamples (hint : BitVec 8) : Option (List (String × Bool × GuestInstructions SP1Field)) := do
  let some w := Export.BootExecution.compile? claim [[hint]] | none
  let ctx := Export.BootExecution.context claim w.hints w.target
  let rows := fun id => ((Export.BootInstructionRows.slot ctx id).table w.rows).table
  guard (InstructionChipId.all.all fun id => (rows id).length ≤ instructionCapacity id)
  let pack := Air.Flat.TableRegistry.pack Export.BootInstructionRows.component instructionCapacity InstructionChipId.all
  let branch ← forgeSelector (rows .branch) (varFromOffset BranchChip.Inputs 0).isBeq
  let addi ← forgeSelector (rows .addi) (varFromOffset AddiChip.Inputs 0).is_real
  let label := s!"hint-{hint.toNat}"
  return [(label++"-native",true,pack rows),
    (label++"-forged-beq",false,pack (Function.update rows .branch branch)),
    (label++"-forged-addi",false,pack (Function.update rows .addi addi)),
    (label++"-reordered-addi",true,pack (Function.update rows .addi (rows .addi).reverse))]

/-- Both guest paths share these public provider heights. -/
private def byteCapacity (j : Fin 23) : Nat :=
  match j.val with
  | 0 => 8
  | 19 => 32
  | 22 => 64
  | _ => 1

private abbrev GuestByteRows :=
  Air.Flat.TableRegistry.Input Export.BootByteRows.component byteCapacity (List.finRange 23)

private def editFirstColumn (rows : List (Array SP1Field)) (column : Expression SP1Field) (f : SP1Field → SP1Field) :
    Option (List (Array SP1Field)) := do
  let .var v := column | none
  let row ← rows.head?
  let old ← row[v.index]?
  return rows.set 0 (row.setIfInBounds v.index (f old))

private def byteSamples (hint : BitVec 8) : Option (List (String × Bool × GuestByteRows SP1Field)) := do
  let some w := Export.BootExecution.compile? claim [[hint]] | none
  let ctx := Export.BootExecution.context claim w.hints w.target
  let rows := fun j => ((Export.BootByteRows.slot ctx j).table w.rows).table
  guard ((List.finRange 23).all fun j => (rows j).length ≤ byteCapacity j)
  let pack := Air.Flat.TableRegistry.pack Export.BootByteRows.component byteCapacity (List.finRange 23)
  let vars := varFromOffset ByteChip.PairInputs (F := SP1Field) 0
  let rangeVars := varFromOffset RangeChip.Inputs (F := SP1Field) 0
  let edit (j : Fin 23) (column : Expression SP1Field) (f : SP1Field → SP1Field) := do
    let changed ← editFirstColumn (rows j) column f
    return pack (Function.update rows j changed)
  let invalidByte ← edit 0 vars.b (fun _ => 256)
  let invalidRange ← edit 19 rangeVars.a (fun _ => 8192)
  guard ((rows 6).isEmpty)
  let invalidZero := pack (Function.update rows 6 [(toElements (M := RangeChip.Inputs) (⟨1,0⟩ : RangeChip.Inputs SP1Field)).toArray])
  let changedCount ← edit 0 vars.multiplicity (· + 1)
  let label := s!"hint-{hint.toNat}"
  return [(label++"-native",true,pack rows),(label++"-byte-256",false,invalidByte),
    (label++"-range-13-overflow",false,invalidRange),(label++"-nonzero-range-0",false,invalidZero),
    (label++"-changed-count",true,changedCount)]

/-- The guest retires four ECALLs. One slot per other control table also admits the crossing probes. -/
private def controlCapacity : Export.BootControlRows.Kind → Nat
  | .ecall => 4
  | _ => 1

private def tableCapacity : Export.BootTableRows.Family → Nat
  | .instruction id => instructionCapacity id
  | .byteProvider j => byteCapacity j
  | .control k => controlCapacity k

private abbrev FullGuest := Export.BootTableRelease.Input claim (Export.BootExecution.hintCapacity 2 8 4)
  ramCapacity 32 3 tableCapacity

private abbrev GuestSubmission := Export.BootProviders.Submission claim 2 8 4 ramCapacity

private def replaceFamily (s : GuestSubmission) (f : Export.BootTableRows.Family) (rs : List (Array SP1Field)) : GuestSubmission :=
  {s with opening.remaining := s.opening.remaining.setIfInBounds (Export.BootTableRows.position f).val rs}

private def changeByteCount (s : GuestSubmission) : Option GuestSubmission := do
  let byte := Export.BootTableRows.Family.byteProvider 0
  let count := (varFromOffset ByteChip.PairInputs (F := SP1Field) 0).multiplicity
  return replaceFamily s byte (← editFirstColumn (Export.BootTableRelease.cells s.opening byte) count (· + 1))

private abbrev GuestControls :=
  Air.Flat.TableRegistry.Input Export.BootControlRows.component controlCapacity Export.BootControlRows.all

/-- Both generated refresh rows cross the 24-bit clock window; the state row also carries the PC.
The short guest has neither event on its own tape. -/
private def insertRefreshes (s : GuestSubmission) : Option GuestSubmission := do
  let memory := (toElements (TraceGen.memoryBumpCols (p := SP1Prime) ⟨1,0,2^24-1,2^24+7⟩)).toArray
  let state := (toElements (TraceGen.stateBumpCols (p := SP1Prime) ⟨0,2^24+1,2^16,0,0⟩)).toArray
  guard (memory.size == (Export.BootControlRows.component .memoryBump).width && state.size == (Export.BootControlRows.component .stateBump).width)
  let cells := Export.BootTableRelease.cells s.opening
  guard ((cells (.control .memoryBump)).isEmpty && (cells (.control .stateBump)).isEmpty)
  return replaceFamily (replaceFamily s (.control .memoryBump) [memory]) (.control .stateBump) [state]

private def controlSamples (hint : BitVec 8) : Option (List (String × Bool × GuestControls SP1Field)) := do
  let s ← Export.BootProviders.compile? claim 2 8 4 ramCapacity [[hint]]
  let crossed ← insertRefreshes s
  let cells (source : GuestSubmission) (k : Export.BootControlRows.Kind) := Export.BootTableRelease.cells source.opening (.control k)
  let pack := Air.Flat.TableRegistry.pack Export.BootControlRows.component controlCapacity Export.BootControlRows.all
  guard (Export.BootControlRows.all.all fun k => (cells s k).length ≤ controlCapacity k)
  let change (base : GuestSubmission) (k : Export.BootControlRows.Kind) (column : Expression SP1Field) (edit : SP1Field → SP1Field) := do
    let rows ← editFirstColumn (cells base k) column edit
    return pack (Function.update (cells base) k rows)
  let memory ← change crossed .memoryBump (varFromOffset MemoryBumpChip.Inputs 0).access.access_timestamp.compare_low (fun _ => 1)
  let state ← change crossed .stateBump (varFromOffset StateBumpChip.Inputs 0).is_clk (fun _ => 0)
  let ecall ← change s .ecall (varFromOffset SyscallInstrsChip.Inputs 0).is_real (fun _ => 2)
  let halt ← change s .halt (varFromOffset HostHaltChip.Inputs 0).call.result[0] (· + 1)
  let padding := [((toElements (M := HaltChip.Inputs) ({HaltChip.paddingInputs with is_real := 1} : HaltChip.Inputs SP1Field))).toArray]
  let forgedGate (k : Export.BootControlRows.Kind) (gate : Expression SP1Field) := do
    let blank := [Array.replicate (Export.BootControlRows.component k).width (0 : SP1Field)]
    let changed ← editFirstColumn blank gate (fun _ => 2)
    return pack (Function.update (cells s) k changed)
  let noop ← forgedGate .noop (varFromOffset HostNoopChip.RowInput 0).2
  let nonempty ← forgedGate (.hintLength false) (varFromOffset HostHintLengthChip.RowInput 0).2
  let empty ← forgedGate (.hintLength true) (varFromOffset HostHintLengthChip.RowInput 0).2
  let label := s!"hint-{hint.toNat}-"
  return [(label++"native",true,pack (cells s)),(label++"crossings",true,pack (cells crossed)),
    (label++"bad-memory-comparison",false,memory),(label++"missing-clock-carry",false,state),
    (label++"active-halt-padding",false,pack (Function.update (cells s) .haltPadding padding)),
    (label++"ecall-selector",false,ecall),(label++"halt-result",false,halt),(label++"noop-selector",false,noop),
    (label++"nonempty-hint-selector",false,nonempty),(label++"empty-hint-selector",false,empty)]

/-- Re-encode every case from a single native submission, with one public allocation.
Changing a multiplicity alone preserves the provider's local equations. The compiled
boot test also checks that this change fails the retained native Byte balance. -/
private def tableSamples (hint : BitVec 8) : Option (List (String × Bool × FullGuest SP1Field)) := do
  let s ← Export.BootProviders.compile? claim 2 8 4 ramCapacity [[hint]]
  let encode := Export.BootTableRelease.input? claim ramCapacity 32 3 tableCapacity
  let original ← encode s
  let cells := Export.BootTableRelease.cells s.opening
  let replace := replaceFamily s
  let branch := Export.BootTableRows.Family.instruction .branch
  let addi := Export.BootTableRows.Family.instruction .addi
  let forged ← forgeSelector (cells branch) (varFromOffset BranchChip.Inputs 0).isBeq
  let badBranch ← encode (replace branch forged)
  let forgedAddi ← forgeSelector (cells addi) (varFromOffset AddiChip.Inputs 0).is_real
  let badAddi ← encode (replace addi forgedAddi)
  let reordered ← encode (replace addi (cells addi).reverse)
  guard (toElements (M := FullGuest) reordered != toElements (M := FullGuest) original)
  guard ((encode (replace branch (cells branch ++ cells branch))).isNone)
  let byte := Export.BootTableRows.Family.byteProvider 0
  let range := Export.BootTableRows.Family.byteProvider 19
  let vars := varFromOffset ByteChip.PairInputs (F := SP1Field) 0
  let badByte ← editFirstColumn (cells byte) vars.b (fun _ => 256)
  let byteOverflow ← encode (replace byte badByte)
  let badRange ← editFirstColumn (cells range) (varFromOffset RangeChip.Inputs 0).a (fun _ => 8192)
  let rangeOverflow ← encode (replace range badRange)
  let unpaidByte ← encode (← changeByteCount s)
  guard (toElements (M := FullGuest) unpaidByte != toElements (M := FullGuest) original)
  guard ((encode (replace range (cells range ++ cells range))).isNone)
  let withCount := {s with opening.registerCounts := s.opening.registerCounts.set 0 (s.opening.registerCounts[0]+1)}
  let unpaidReg ← encode withCount
  let label := s!"hint-{hint.toNat}"
  return [(label++"-native",true,original),(label++"-forged-beq",false,badBranch),
    (label++"-forged-addi",false,badAddi),(label++"-reordered-addi",true,reordered),
    (label++"-unpaid-register",false,unpaidReg),(label++"-byte-256",false,byteOverflow),
    (label++"-range-13-overflow",false,rangeOverflow),(label++"-changed-byte-count",true,unpaidByte)]

/-- Check both boot paths through the executable verifier. A changed multiplicity
passes the matrix alone, a forged selector fails it, and an honest witness must
open its own submitted cells. -/
private def checkTableOpenings : IO Unit := do
  let assertion := Export.BootTableRelease.circuit claim (Export.BootExecution.hintCapacity 2 8 4) ramCapacity 32 3 tableCapacity
  let system ← IO.ofExcept (CleanArkLib.AssertionR1CS.compile assertion SP1Prime 1)
  let ops := (CleanArkLib.assertionOps assertion).toFlat
  for hint in ([0,1] : List (BitVec 8)) do
    let some honest := Export.BootProviders.compile? claim 2 8 4 ramCapacity [[hint]]
      | throw (IO.userError "guest compiler failed")
    let some unpaid := changeByteCount honest | throw (IO.userError "missing Byte publication")
    let branch := Export.BootTableRows.Family.instruction .branch
    let some forged := forgeSelector (Export.BootTableRelease.cells honest.opening branch) (varFromOffset BranchChip.Inputs 0).isBeq
      | throw (IO.userError "missing branch selector")
    let some crossed := insertRefreshes honest | throw (IO.userError "could not construct canonical refresh rows")
    for (label,source,matrix,expected) in [("native",honest,true,true),("unpaid-byte",unpaid,true,false),
        ("unfunded-refreshes",crossed,true,false),
        ("forged-beq",replaceFamily honest branch forged,false,false)] do
      let some x := Export.BootTableRelease.input? claim ramCapacity 32 3 tableCapacity source
        | throw (IO.userError s!"{label} exceeds the fixture capacity")
      let some z := ProductWitness.assertionAssignment? SP1Prime 1 ops
        (toElements (M := FullGuest) x).toArray (numPrvInputs := size FullGuest)
        | throw (IO.userError s!"could not construct {label} witness")
      let privateCells := z.extract 1 z.size
      if length : privateCells.size = system.signals - 1 then
        let wit := fun (i : Fin (system.signals - 1)) => privateCells[i.val]'(length.symm ▸ i.isLt)
        unless z[0]? == some 1 && CleanArkLib.check system.rows (fun _ : Fin 0 => (0 : SP1Field)) wit == matrix do
          throw (IO.userError s!"{label} matrix verdict disagreed")
        unless Export.BootTableRelease.checkWitness system source wit == expected do
          throw (IO.userError s!"{label} opening verdict disagreed")
        if expected && Export.BootTableRelease.checkWitness system unpaid wit then
          throw (IO.userError "honest witness opened a different submission")
      else throw (IO.userError s!"{label} private witness length disagreed")
    IO.println s!"PASS hint-{hint.toNat}: honest, unpaid Byte, unfunded refreshes, substituted opening and forged branch"

private def writeJson (path : System.FilePath) (value : Json) := IO.FS.writeFile path (value.compress ++ "\n")

private def exportCases (dir : System.FilePath) (idx : TypeMap) [ProvableType idx] (a : FormalAssertion SP1Field idx)
    (samples : BitVec 8 → Option (List (String × Bool × idx SP1Field))) (emitWasm := true) : IO Unit := do
  let n := size idx
  let ops := (a.main (varFromOffset idx 0)).operations n
  let names := (List.range n).map fun i => s!"v{i}"
  let r1cs ← IO.ofExcept (compileR1CS SP1Prime n names [] ops 1 (numPrvInputs := n))
  IO.FS.createDirAll (dir / "inputs")
  IO.FS.createDirAll (dir / "witnesses")
  IO.FS.writeFile (dir / "circuit.r1cs.json") (r1cs ++ "\n")
  if emitWasm then
    let wasm ← IO.ofExcept (compileModule SP1Prime n names [] ops 1 (numPrvInputs := n))
    IO.FS.writeBinFile (dir / "circuit.wasm") wasm
  writeJson (dir / "layout.json") (Json.mkObj [("inputNames",toJson names),("publicInputNames",Json.arr #[])])
  let mut cases := #[]
  for hint in ([0,1] : List (BitVec 8)) do
    let some rows := samples hint | throw (IO.userError s!"could not construct guest samples for input {hint.toNat}")
    for (name,accepted,input) in rows do
      let data := (toElements (M := idx) input).toArray
      let some z := ProductWitness.assertionAssignment? SP1Prime 1 ops.toFlat data (numPrvInputs := n)
        | throw (IO.userError s!"could not generate intermediate signals for {name}")
      writeJson (dir / "inputs" / s!"{name}.json") (Json.mkObj (names.zip (data.toList.map fun f => toJson (toString f.val))))
      writeJson (dir / "witnesses" / s!"{name}.json") (toJson (z.map fun f => toString f.val))
      cases := cases.push (Json.mkObj [("id",toJson name),("accepted",toJson accepted)])
  writeJson (dir / "cases.json") (.arr cases)
  IO.println s!"Exported {cases.size} assignments on one {n}-input circuit in {dir}."

def main (args : List String) : IO UInt32 := do
  if args == ["--check-guest-openings"] then
    checkTableOpenings
    return 0
  if let ["--guest-control-rows",output] := args then
    exportCases output GuestControls (Air.Flat.TableRegistry.circuit Export.BootControlRows.component controlCapacity Export.BootControlRows.all) controlSamples false
    return 0
  if let ["--guest-byte-rows",output] := args then
    exportCases output GuestByteRows (Export.BootByteRows.circuit byteCapacity) byteSamples false
    return 0
  if let ["--guest-table-release",output] := args then
    exportCases output FullGuest (Export.BootTableRelease.circuit claim (Export.BootExecution.hintCapacity 2 8 4)
      ramCapacity 32 3 tableCapacity) tableSamples false
    return 0
  if let ["--guest-instruction-rows",output] := args then
    exportCases output GuestInstructions (Export.BootInstructionRows.circuit instructionCapacity) instructionSamples false
    return 0
  if let ["--guest-reader-rows",output] := args then
    exportCases output GuestReaders (Export.BootReaderRelease.circuit claim
      (Export.BootExecution.hintCapacity 2 8 4) ramCapacity 32 3) readerSamples false
    return 0
  if let ["--guest-snapshot-balance",output] := args then
    exportCases output GuestSnapshot (Export.BootSnapshotRelease.circuit claim
      (Export.BootExecution.hintCapacity 2 8 4) ramCapacity 32 3) snapshotSamples false
    return 0
  if let ["--guest-register-balance",output] := args then
    exportCases output GuestRegisterBalance (Export.BootRegisterBalance.withProviders claim
      (Export.BootExecution.hintCapacity 2 8 4) ramCapacity 32) registerBalanceSamples false
    return 0
  if let ["--guest-providers",output] := args then
    exportCases output GuestProviders (Export.BootProviders.circuit claim (Export.BootExecution.hintCapacity 2 8 4) ramCapacity)
      guestProviderSamples false
    return 0
  if let ["--guest-table",output] := args then
    exportCases output GuestTable (Export.BootRamPublications.circuit claim.image.memorySnapshot 8 2 129) guestTableSamples false
    return 0
  if let ["--guest-ports",output] := args then
    exportCases output GuestPort (Export.PrivateRamPort.circuit claim.image.memorySnapshot 8) guestPortSamples false
    return 0
  let [output] := args | IO.eprintln "usage: exportRamEdges --check-guest-openings OR [--guest-ports|--guest-table|--guest-providers|--guest-register-balance|--guest-snapshot-balance|--guest-reader-rows|--guest-instruction-rows|--guest-table-release|--guest-control-rows|--guest-byte-rows] OUTPUT_DIRECTORY"; return 2
  let dir := System.FilePath.mk output
  let s := claim.image.memorySnapshot
  exportCases dir (CutInput 8) (cutCircuit s 8) samples
  exportCases (dir / "endpoints") (EndsInput 8) (endsCircuit s 8) endSamples
  exportCases (dir / "intervals") (Export.PrivateRamInterval.Input intervalSource 1)
    (Export.PrivateRamInterval.circuit intervalSource 1) intervalSamples
  exportCases (dir / "ports") (Export.PrivateRamPort.Input intervalSource 1)
    (Export.PrivateRamPort.circuit intervalSource 1) portSamples
  exportCases (dir / "batch") SmallBatch (Export.BootRamPublications.circuit intervalSource 0 1 4) batchSamples
  return 0
