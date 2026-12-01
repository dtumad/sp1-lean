import SP1Clean.Export.BoundaryPayloadSources
import ToClean.Air.TableSlot

/-! # Payload source records on the original native witness

The eleven RAM ports and two host headers are decoded from the original tables at
their installed slots and local offsets. Disabled sites remain available through
the paired occurrence lists. Only unit sites enter the execution-level sums.
-/

namespace SP1Clean.Export.NativeShard.SpatialReads.Payload
open Circuit Air.Flat Semantics BoundaryPayload
private abbrev F := ZMod SP1Prime

/-- Every original RAM family, in physical publisher enumeration order. -/
def ramFamilies : List RamSources.Family :=
  RamSources.instructions.attach.map (fun i => .ordinary i.val i.property) ++ [.hint false,.hint true]

/-- Both actual host headers that can change host payload. -/
def hostFamilies : List HostSources.Family := [.hintRead,.write]

/-- The preexisting physical slot, before publication of any new signed receipts. -/
def sourceSlot (ctx : InstalledAssembly.Context) (f : Publisher) :
    TableSlot (prior ctx).tables (original ctx f) := TableSlot.ofGetElem? (original_at ctx f)

/-- Evaluate a source projection on every original physical row in order. -/
def occurrences {M : TypeMap} [ProvableType M] (component : Component F)
    (proj : Receipt.Projection F component.Input M) (table : Table F) : List (F × M F) :=
  table.table.map fun row =>
    let env := table.environment row
    (env (proj.gate component.rowInputVar component.rowOffset),
      eval env (proj.message component.rowInputVar component.rowOffset))

/-- Signed gate and message for every physical row in one original RAM table. -/
def ramOccurrences (ctx : InstalledAssembly.Context) (w : EnsembleWitness (prior ctx)) (f : RamSources.Family) :
    List (F × HostRamAccessChip.Message F) :=
  occurrences (RamSources.original f) (RamSources.projection f) ((sourceSlot ctx (.inl f)).table w)

/-- Signed gate and message for every physical row in one original host table. -/
def hostOccurrences (ctx : InstalledAssembly.Context) (w : EnsembleWitness (prior ctx)) (f : HostSources.Family) :
    List (F × HostHeader F) :=
  occurrences (HostSources.original (HostResources.names ctx) f) (HostSources.projection (HostResources.names ctx) f)
    ((sourceSlot ctx (.inr f)).table w)

/-- All active RAM transfers, retaining the actual prior, post, key and retirement clock. -/
def ramRecords (ctx : InstalledAssembly.Context) (w : EnsembleWitness (prior ctx)) : List (HostRamAccessChip.Message F) :=
  ((ramFamilies.flatMap (ramOccurrences ctx w)).filter (fun r => r.1 = 1)).map Prod.snd

/-- All active HINT_READ and WRITE headers with unpadded length and original classified route. -/
def hostRecords (ctx : InstalledAssembly.Context) (w : EnsembleWitness (prior ctx)) : List (HostHeader F) :=
  ((hostFamilies.flatMap (hostOccurrences ctx w)).filter (fun r => r.1 = 1)).map Prod.snd

/-- Both representations carry the retiring instruction's clock. -/
def hostClock (h : HostHeader F) : ℕ :=
  if h.hint = 1 then clkNat h.clock[1] h.clock[0] else Address.toNat h.clock

/-- The signed host contribution determined by the original header's activity and classified flags. -/
def hostDelta (h : HostHeader F) : ℤ :=
  let n : ℤ := Address.toNat h.length
  let flags := WriteEffects.flagsFor h.route
  if h.hint = 1 then -(8+n)
  else if flags.ignored = 1 then 0
  else if flags.direct = 1 then 8+n
  else if flags.hook = 1 then -8
  else n

/-- The signed work of this original host occurrence at a cut. -/
def hostBefore (cut : ℕ) (h : HostHeader F) : ℤ := if hostClock h < cut then hostDelta h else 0

end SP1Clean.Export.NativeShard.SpatialReads.Payload
