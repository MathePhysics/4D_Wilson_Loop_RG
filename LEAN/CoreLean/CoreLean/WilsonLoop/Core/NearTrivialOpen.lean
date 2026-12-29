module

public import CoreLean.WilsonLoop.Core.UnitAverageNearTrivial
public import CoreLean.WilsonLoop.Lattice.ConfigMove

/-!
# The hypothesis of `lem:unit-average-bond` holds near a configuration which satisfies it

The hypothesis of the Core's `lem:unit-average-bond` (`Continuum Limit Drafts/BALABAN_CORE.tex`) at
a bond `c` of `T^{(m)}` asks that the configuration be, after a gauge transformation `u`, a small
field `e^{iA}` on the bonds of the two blocks of `c` (`IsNearTrivialWith`).  If `V₀` satisfies it
with the radius `ρ < log 2`, every configuration `V` near `V₀` satisfies it with the same
transformation, every radius `ρ' > ρ`, and the form `A = (1/i) Log V^u` of the logarithmic chart
at `1` (`Config.logChart`): on the bonds of the two blocks, `V₀^u = e^{iA₀}` lies within `1` of
`1`, where `Log` is continuous, and `Log e^{iA₀} = iA₀` for `‖A₀‖ < log 2` (`LogM_exp`).  In the
matrix coordinates of the configurations (`Config.ofForm`), the hypothesis thus holds on a
neighbourhood of the values of `V₀`, with every larger radius.

## Main statements

* `CoreLean.WilsonLoop.IsNearTrivialWith.eventually_ofForm`: the configurations `ofForm X` of
  the `1`-forms `X` near the values of `V₀` satisfy the hypothesis with the radius `ρ'`.
* `CoreLean.WilsonLoop.eventually_isNearTrivialWith_ofForm`: the case of the trivial
  configuration, with every radius `ρ' > 0`.

## References

* Core `lem:unit-average-bond`, `lem:chart`(iv).
-/

@[expose] public section

open Filter NormedSpace
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N m L : ℕ} [NeZero (L * m)] {G : GaugeGroup N} {c : Fin 4 × Site m}

/-- **The hypothesis of `lem:unit-average-bond` holds near a configuration which satisfies it**
(derived; not stated in the Core): if `V₀` is, after the transformation `u`, the field `e^{iA₀}`
on the bonds of the two blocks of `c`, with `‖A₀‖_c ≤ ρ < log 2`, then for every `ρ' > ρ` the
configurations `ofForm X` of the `1`-forms `X` near the values of `V₀` are, after the same
transformation, the fields `e^{iA}` of the forms `A = (1/i) Log (ofForm X)^u` of the chart at `1`
(`Config.logChart`), with `‖A‖_c ≤ ρ'`.  At `X = toForm V₀` the form is `A₀` on the bonds of the
blocks (`LogM_exp`), and it is continuous there since `e^{iA₀}` lies within `1` of `1`
(`norm_exp_sub_one_lt_one`). -/
theorem IsNearTrivialWith.eventually_ofForm {V₀ : Config N (L * m)} {ρ ρ' : ℝ}
    {u : Site (L * m) → (Matrix (Fin N) (Fin N) ℂ)ˣ} {A₀ : Form1 N (L * m)}
    (h : IsNearTrivialWith L G V₀ c ρ u A₀) (hρ' : ρ < ρ') (hρ : ρ < Real.log 2) :
    ∀ᶠ X in 𝓝 (Config.toForm V₀), IsNearTrivialWith L G (Config.ofForm X) c ρ' u
      (Config.logChart 1 ((Config.ofForm X).gauge u)) := by
  obtain ⟨W, hW⟩ : ∃ W : Form1 N (L * m) → Fin 4 → Site (L * m) → Matrix (Fin N) (Fin N) ℂ,
      W = fun X σ w ↦ (((Config.ofForm X).gauge u σ w : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
        Matrix (Fin N) (Fin N) ℂ) := ⟨_, rfl⟩
  -- on the bonds of the blocks, at `toForm V₀`, `W = e^{iA₀}` with `‖iA₀‖ < log 2`
  have hW₀ : ∀ b ∈ Form1.bondsIn (blockPair L c.1 c.2),
      W (Config.toForm V₀) b.1 b.2 = exp (Complex.I • A₀ b.1 b.2) ∧
        ‖Complex.I • A₀ b.1 b.2‖ < Real.log 2 := fun b hb ↦ by
    refine ⟨?_, ?_⟩
    · rw [hW]
      dsimp only
      rw [Config.ofForm_toForm, h.gauge_eq b.1 b.2 hb.1 hb.2, expU_val]
    · rw [CoreLean.norm_I_smul]
      exact ((Form1.norm_apply_le_supNormOn A₀ hb).trans h.blockNorm_le).trans_lt hρ
  have hcont : ∀ σ w, ContinuousAt (fun X ↦ W X σ w) (Config.toForm V₀) := fun σ w ↦ by
    have hv := (Config.analyticAt_ofForm_apply_toForm V₀ σ w).continuousAt
    simp only [hW, Config.gauge, Units.val_mul]
    exact (continuousAt_const.mul hv).mul continuousAt_const
  -- near `toForm V₀`, on the bonds of the blocks, `W` lies within `1` of `1` and `‖A‖ < ρ'`
  have hnear : ∀ b ∈ Form1.bondsIn (blockPair L c.1 c.2),
      ∀ᶠ X in 𝓝 (Config.toForm V₀), ‖W X b.1 b.2 - 1‖ < 1 ∧
        ‖(1 / Complex.I : ℂ) • LogM (W X b.1 b.2)‖ < ρ' := fun b hb ↦ by
    obtain ⟨he, hn⟩ := hW₀ b hb
    have h1 : ‖W (Config.toForm V₀) b.1 b.2 - 1‖ < 1 := by
      rw [he]
      exact norm_exp_sub_one_lt_one hn
    have hA : ContinuousAt (fun X ↦ (1 / Complex.I : ℂ) • LogM (W X b.1 b.2))
        (Config.toForm V₀) :=
      ((analyticOnNhd_LogM (W (Config.toForm V₀) b.1 b.2) h1).continuousAt.comp
        (f := fun X ↦ W X b.1 b.2)
        (hcont b.1 b.2)).const_smul (1 / Complex.I : ℂ)
    have hA₀ : (1 / Complex.I : ℂ) • LogM (W (Config.toForm V₀) b.1 b.2) = A₀ b.1 b.2 := by
      rw [he, LogM_exp hn, smul_smul, one_div_mul_cancel Complex.I_ne_zero, one_smul]
    have hlt : ‖(1 / Complex.I : ℂ) • LogM (W (Config.toForm V₀) b.1 b.2)‖ < ρ' := by
      rw [hA₀]
      exact ((Form1.norm_apply_le_supNormOn A₀ hb).trans h.blockNorm_le).trans_lt hρ'
    have hc1 : ContinuousAt (fun X ↦ ‖W X b.1 b.2 - 1‖) (Config.toForm V₀) :=
      ((hcont b.1 b.2).sub continuousAt_const).norm
    exact (hc1.eventually (gt_mem_nhds h1)).and (hA.norm.eventually (gt_mem_nhds hlt))
  have hall : ∀ᶠ X in 𝓝 (Config.toForm V₀), ∀ b ∈ Form1.bondsIn (blockPair L c.1 c.2),
      ‖W X b.1 b.2 - 1‖ < 1 ∧ ‖(1 / Complex.I : ℂ) • LogM (W X b.1 b.2)‖ < ρ' := by
    refine eventually_all.2 fun b ↦ ?_
    by_cases hb : b ∈ Form1.bondsIn (blockPair L c.1 c.2)
    · exact (hnear b hb).mono fun _ hX _ ↦ hX
    · exact .of_forall fun _ h ↦ absurd h hb
  filter_upwards [hall] with X hX
  subst hW
  have hρ'0 : 0 ≤ ρ' := (blockNorm_nonneg c A₀ |>.trans h.blockNorm_le).trans hρ'.le
  refine ⟨h.mem, h.apply_minus, (Form1.supNormOn_le_iff hρ'0).2 fun b hb ↦ ?_,
    fun σ w hw hw' ↦ ?_⟩
  · rw [Config.logChart_one_apply]
    exact (hX b hb).2.le
  · ext1
    rw [Config.logChart_one_apply, expU_val, smul_smul, mul_one_div_cancel Complex.I_ne_zero,
      one_smul]
    exact (exp_LogM (hX (σ, w) ⟨hw, hw'⟩).1).symm

/-- **The configurations near `1` satisfy the hypothesis of `lem:unit-average-bond`** (derived;
not stated in the Core): for every `ρ' > 0` and every bond `c` of `T^{(m)}`, the configurations
`ofForm X` of the `1`-forms `X` near `1` are, with the trivial gauge transformation, the fields
`e^{iA}` of the forms `A = (1/i) Log (ofForm X)` of the chart at `1`, with `‖A‖_c ≤ ρ'`
(`IsNearTrivialWith.eventually_ofForm` at the trivial configuration). -/
theorem eventually_isNearTrivialWith_ofForm (G : GaugeGroup N) (c : Fin 4 × Site m) {ρ' : ℝ}
    (hρ' : 0 < ρ') :
    ∀ᶠ X in 𝓝 (1 : Form1 N (L * m)), IsNearTrivialWith L G (Config.ofForm X) c ρ' 1
      (Config.logChart 1 (Config.ofForm X)) := by
  have h : IsNearTrivialWith L G (1 : Config N (L * m)) c 0 1 0 :=
    ⟨fun _ _ ↦ G.carrier.one_mem, rfl, (blockNorm_zero c).le, fun σ w _ _ ↦ by
      rw [Config.gauge_one, Pi.zero_apply, Pi.zero_apply, smul_zero, expU_zero]; rfl⟩
  simpa only [Config.toForm_one, Config.gauge_one] using
    h.eventually_ofForm hρ' (Real.log_pos one_lt_two)

end CoreLean.WilsonLoop
