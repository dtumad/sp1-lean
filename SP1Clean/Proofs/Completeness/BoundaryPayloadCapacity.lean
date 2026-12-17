module

public import SP1Clean.Math.SP1Field
public import ToClean.Air.DemandPadding

/-! # Capacity of the six physical boundary-payload ledgers

Each RAM transfer and host header contributes one signed source site. The two
word tables, ordinary instruction buckets and original host headers have
separate installed height bounds. Demand padding is applied independently to
the two receiver tables, the contribution groups and the retirement updates.
-/

public section

open Clean

namespace SP1Clean.BoundaryPayload
open Air.Flat.WitnessGeneration

/-- Exact physical site reservations for the six fresh channels follow from the
original supervisor's paid work. All zero-gated interactions are counted. -/
theorem ledger_capacity (events writeBytes ordinary words readHeaders writeHeaders : ℕ)
    (ramActive hostActive retirements : ℕ)
    (eventBudget : events ≤ 2^21) (writeBudget : writeBytes ≤ 2^24)
    (ordinaryPaid : ordinary ≤ 2*events) (wordPaid : 4*words ≤ writeBytes)
    (readPaid : readHeaders ≤ 2^16) (writePaid : writeHeaders ≤ 2^16)
    (ramSites : ramActive ≤ ordinary+words) (hostSites : hostActive ≤ readHeaders+writeHeaders)
    (groupSites : retirements ≤ ramActive+hostActive) :
    let ram := demandHeight ramActive
    let host := demandHeight hostActive
    let parts := demandHeight (ramActive+hostActive)
    let steps := demandHeight retirements
    ordinary + words + ram < SP1Prime ∧ readHeaders + writeHeaders + host < SP1Prime ∧
    ram + host + parts < SP1Prime ∧ 2*parts + steps < SP1Prime ∧
    parts + steps < SP1Prime ∧ 2*steps+2 < SP1Prime := by
  have ram : demandHeight ramActive ≤ 2^23 := demandHeight_le_pow (by omega)
  have host : demandHeight hostActive ≤ 2^17 := demandHeight_le_pow (by omega)
  have parts : demandHeight (ramActive+hostActive) ≤ 2^24 := demandHeight_le_pow (by omega)
  have steps : demandHeight retirements ≤ 2^24 := demandHeight_le_pow (by omega)
  dsimp only [SP1Prime]
  omega

end SP1Clean.BoundaryPayload
