module

public import SP1Clean.Proofs.Completeness.OrdinaryMemoryMessageShape
public import SP1Clean.Proofs.Completeness.OrdinaryRegisterLedger

/-! # The address and new timestamp of every physical ordinary Memory output

The same register and RAM ports that opened the predecessors publish one current header per
operand. Their exact order differs only by the final A write on writing-register adapters.
-/

public section

open Clean

namespace SP1Clean.TraceGen.OrdinaryMemory

open Circuit Air.Flat Channels Semantics Soundness WriteProbe.OrdinarySources

/-- The full clock and address fields of a physical Memory occurrence. -/
abbrev Header := (SP1Field × SP1Field) × (SP1Field × SP1Field × SP1Field)

/-- Project the complete physical header while preserving all three address limbs. -/
@[expose] def header (m : MemoryMsg SP1Field) : Header := ((m.clk_high, m.clk_low), (m.addr0, m.addr1, m.addr2))

/-- The original Memory publisher takes the current CPU clock and the prior port's address. -/
@[expose] def newHeader (v : Trace.RowView SP1Field) (offset : ℕ) (prior : MemoryMsg SP1Field) : Header :=
  ((v.state.clk_high, v.state.clk_0_16 + v.state.clk_16_24 * 65536 + (offset : SP1Field)),
    (prior.addr0, prior.addr1, prior.addr2))

private theorem register_headers (id : InstructionChipId) (v : Trace.RowView SP1Field)
    (ports : v.adapter.imm_b = 0 ∨ v.adapter.imm_c ≠ 0) :
    ((registerPosts id v).map header).Perm
      ((registerPriors v).zipIdx.map fun (m, j) => newHeader v (4 - j) m) := by
  by_cases b : v.adapter.imm_b = 0 <;> by_cases c : v.adapter.imm_c = 0 <;> cases a : readsA id
  all_goals try exact (ports.elim (fun h => (b h).elim) (fun h => (h c).elim))
  all_goals simp [registerPosts, registerPriors, a, b, c, header, rtypeReadBackMessage,
    rtypeWriteMessage, rtypePriorMessage, newHeader, List.zipIdx_cons]
  all_goals first | exact List.perm_middle (l₁ := [_, _]) (l₂ := []) | exact List.Perm.swap _ _ []

/-- The full signed post ledger has one header for the RAM port at +1, and one for each
active register port at +4/+3/+2 in A/B/C order, counting aliases separately. -/
theorem posted_headers (id : InstructionChipId) (r : DecodedInstructionRow SP1Prime) (data : ProverData SP1Field)
    (ports : (r.toChipRow data).view.adapter.imm_b = 0 ∨ (r.toChipRow data).view.adapter.imm_c ≠ 0) :
    let v := (r.toChipRow data).view
    ((posted id r data).map header).Perm
      ((((r.toChipRow data).ramAccess.toList.map ramPriorMessage).map (newHeader v 1)) ++
        ((registerPriors v).zipIdx.map fun (m, j) => newHeader v (4 - j) m)) := by
  intro v
  unfold posted
  rw [List.map_append, List.map_map, List.map_map]
  apply List.Perm.append _ (register_headers id v ports)
  apply List.Perm.of_eq
  apply List.map_congr_left
  intro ram _
  rfl

/-- The installed J/U adapter disables B and C together; all remaining adapters use B. -/
theorem register_ports (id : InstructionChipId) (e : id.Event) :
    (GeneratedInstructionView.eventAdapter id e).imm_b = 0 ∨ (GeneratedInstructionView.eventAdapter id e).imm_c ≠ 0 := by
  cases id <;> first | exact Or.inl rfl | exact Or.inr one_ne_zero

end SP1Clean.TraceGen.OrdinaryMemory
