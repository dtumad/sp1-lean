module

public import Clean.Circuit.Channel

/-! # Evaluate a counted emission using Clean's push semantics

`Channel.emitted` and `Channel.pushedIf` construct the same raw push. Clean's
`pushedIfValue` accepts an arbitrary field multiplicity. This lemma gives `simp`
a pattern for `emitted` without introducing a second interaction constructor.
Booleanity remains a separate obligation for a conditional push. -/

public section

namespace Clean.Channel

variable {F : Type} [FiniteField F] {Message : TypeMap} [ProvableType Message]

theorem eval_emitted {channel : Channel F Message} {mult : Expression F}
    {msg : Message (Expression F)} {env : Environment F} :
    (channel.emitted mult msg).toRaw.eval env = channel.pushedIfValue (env mult) (eval env msg) := by
  simpa only [circuit_norm, Clean.pushedIf] using
    eval_pushedIf (channel := channel) (enabled := mult) (msg := msg) (env := env)

end Clean.Channel
