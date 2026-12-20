module

public import SP1Clean.Export.BoundaryPayloadSources
public import ToClean.Air.TableSlot

/-! # Payload source records on the original native witness

The eleven RAM ports and two host headers are decoded from the original tables at
their installed slots and local offsets. Disabled sites remain available through
the paired occurrence lists. Only unit sites enter the execution-level sums.
-/

public section

open Clean hiding Table

namespace SP1Clean.Export.NativeShard.SpatialReads.Payload
open Circuit Air.Flat Semantics BoundaryPayload

/-- Every original RAM family, in physical publisher enumeration order. -/
@[expose] def ramFamilies : List RamSources.Family :=
  RamSources.instructions.attach.map (fun i => .ordinary i.val i.property) ++ [.hint false,.hint true]

/-- Both actual host headers that can change host payload. -/
@[expose] def hostFamilies : List HostSources.Family := [.hintRead,.write]

/-- The preexisting physical slot, before publication of any new signed receipts. -/
@[expose] def sourceSlot (ctx : InstalledAssembly.Context) (f : Publisher) :
    TableSlot (prior ctx).tables (original ctx f) := TableSlot.ofGetElem? (original_at ctx f)

/-- Evaluate a source projection on every original physical row in order. -/
@[expose] def occurrences {M : TypeMap} [ProvableType M] (component : Component SP1Field)
    (proj : Receipt.Projection SP1Field component.Input M) (table : Table SP1Field) : List (SP1Field × M SP1Field) :=
  table.table.map fun row =>
    let env := table.environment row
    (env (proj.gate component.rowInputVar component.rowOffset),
      eval env (proj.message component.rowInputVar component.rowOffset))

/-- Signed gate and message for every physical row in one original RAM table. -/
@[expose] def ramOccurrences (ctx : InstalledAssembly.Context) (w : EnsembleWitness (prior ctx)) (f : RamSources.Family) :
    List (SP1Field × HostRamAccessChip.Message SP1Field) :=
  occurrences (RamSources.original f) (RamSources.projection f) ((sourceSlot ctx (.inl f)).table w)

/-- Signed gate and message for every physical row in one original host table. -/
@[expose] def hostOccurrences (ctx : InstalledAssembly.Context) (w : EnsembleWitness (prior ctx)) (f : HostSources.Family) :
    List (SP1Field × HostHeader SP1Field) :=
  occurrences (HostSources.original (HostResources.names ctx) f) (HostSources.projection (HostResources.names ctx) f)
    ((sourceSlot ctx (.inr f)).table w)

/-- All active RAM transfers, retaining the actual prior, post, key and retirement clock. -/
@[expose] def ramRecords (ctx : InstalledAssembly.Context) (w : EnsembleWitness (prior ctx)) : List (HostRamAccessChip.Message SP1Field) :=
  ((ramFamilies.flatMap (ramOccurrences ctx w)).filter (fun r => r.1 = 1)).map Prod.snd

/-- All active HINT_READ and WRITE headers with unpadded length and original classified route. -/
@[expose] def hostRecords (ctx : InstalledAssembly.Context) (w : EnsembleWitness (prior ctx)) : List (HostHeader SP1Field) :=
  ((hostFamilies.flatMap (hostOccurrences ctx w)).filter (fun r => r.1 = 1)).map Prod.snd

/-- Both representations carry the retiring instruction's clock. -/
@[expose] def hostClock (h : HostHeader SP1Field) : ℕ :=
  if h.hint = 1 then clkNat h.clock[1] h.clock[0] else Address.toNat h.clock

/-- The signed host contribution determined by the original header's activity and classified flags. -/
@[expose] def hostDelta (h : HostHeader SP1Field) : ℤ :=
  let n : ℤ := Address.toNat h.length
  let flags := WriteEffects.flagsFor h.route
  if h.hint = 1 then -(8+n)
  else if flags.ignored = 1 then 0
  else if flags.direct = 1 then 8+n
  else if flags.hook = 1 then -8
  else n

/-- The signed work of this original host occurrence at a cut. -/
@[expose] def hostBefore (cut : ℕ) (h : HostHeader SP1Field) : ℤ := if hostClock h < cut then hostDelta h else 0

end SP1Clean.Export.NativeShard.SpatialReads.Payload
