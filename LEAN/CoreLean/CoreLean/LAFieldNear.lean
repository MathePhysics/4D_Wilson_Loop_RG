module

public import CoreLean.SA2d
public import CoreLean.DT2
public import Mathlib.MeasureTheory.Integral.TorusIntegral

@[expose] public section

/-! # The bounds of a field on a domain at a nearby field

The three numbers of `FieldBounds` (`eq:cube-field`, `eq:direct-field`) are seminorms in the field, and on the finite
lattice each is at most a constant times the supremum norm: `a_j|𝓗(b)| ≤ a_j‖𝓗‖`, `a_j²|∇_U𝓗| ≤ (2a_j²/a₀)‖𝓗‖` for a
gauge field `U` (the conjugation by `U` is an isometry), and the Hölder quotient of `∇_U𝓗` is at most
`L^{jβ}(4a_j²/a₀)‖𝓗‖`, the distance of two different sites being at least `1`. So the bounds at `η` for `𝓗` give the bounds
at `η + K_j‖𝓗' − 𝓗‖` for `𝓗'` (`FieldBounds.of_near`), with `K_j ≔ a_j + (2a_j²/a₀)(1 + 2L^{jβ})` (`fbConst`). This is
used to show that the constituent functions are complex differentiable at every field near a given one.
* `fbConst`, `norm_Dfw_le`, `FieldBounds.of_near`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The constant `K_j`** (see the module documentation). -/
def fbConst (S : SeqDom) (j : ℕ) (β : ℝ) : ℝ :=
  sp S.L S.k j + sp S.L S.k j ^ 2 * (2 / a0 S) * (1 + 2 * ((S.L : ℝ) ^ j) ^ β)

lemma fbConst_nonneg (S : SeqDom) (j : ℕ) (β : ℝ) : 0 ≤ fbConst S j β := by
  unfold fbConst
  have := Lattices.sp_pos (k := S.k) S.Lpos j
  have := a0_pos S
  have : 0 ≤ ((S.L : ℝ) ^ j) ^ β := Real.rpow_nonneg (by positivity) _
  positivity

/-- `|∇_{U,μ}A_ν(x)| ≤ (2/a₀)‖A‖` for a gauge field `U`. -/
lemma norm_Dfw_le {S : SeqDom} {G : GaugeGroup N} {U : Config N (SequenceAverages.N0 S)}
    (hU : ∀ μ x, U μ x ∈ G.carrier) (A : Form1 N (SequenceAverages.N0 S)) (μ ν : Fin 4)
    (x : Site (SequenceAverages.N0 S)) : ‖Dfw (aC S) U μ (A ν) x‖ ≤ 2 / a0 S * ‖A‖ := by
  have ha := a0_pos S
  have h1 : ‖A ν (x + unit _ μ)‖ ≤ ‖A‖ := (norm_le_pi_norm (A ν) _).trans (norm_le_pi_norm A ν)
  have h2 : ‖A ν x‖ ≤ ‖A‖ := (norm_le_pi_norm (A ν) _).trans (norm_le_pi_norm A ν)
  unfold Dfw
  rw [norm_smul, norm_inv]
  have hn : ‖aC S‖ = a0 S := by
    show ‖((a0 S : ℝ) : ℂ)‖ = a0 S
    rw [Complex.norm_real, Real.norm_of_nonneg ha.le]
  rw [hn]
  have h3 : ‖Ad (U μ x) (A ν (x + unit _ μ)) - A ν x‖ ≤ 2 * ‖A‖ := by
    refine (norm_sub_le _ _).trans ?_
    rw [SmallPlaquettes.norm_Ad_unitary G (hU μ x)]
    linarith
  calc (a0 S)⁻¹ * ‖Ad (U μ x) (A ν (x + unit _ μ)) - A ν x‖ ≤ (a0 S)⁻¹ * (2 * ‖A‖) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = 2 / a0 S * ‖A‖ := by ring

/-- **The bounds `FieldBounds` at a nearby field** (see the module documentation). -/
theorem FieldBounds.of_near {S : SeqDom} {G : GaugeGroup N} {X : Set (Tor (ellT S.L S.mT))} {j : ℕ}
    {U : Config N (SequenceAverages.N0 S)} {β h : ℝ} {H H' : Form1 N (SequenceAverages.N0 S)}
    (hU : ∀ μ x, U μ x ∈ G.carrier) (hβ : 0 ≤ β) (hF : FieldBounds S X j U β h H) :
    FieldBounds S X j U β (h + fbConst S j β * ‖H' - H‖) H' := by
  set D := H' - H with hD
  have hH' : H' = H + D := by rw [hD]; abel
  have hsp := Lattices.sp_pos (k := S.k) S.Lpos j
  have ha := a0_pos S
  have hDn := norm_nonneg D
  have hLj : (0 : ℝ) < (S.L : ℝ) ^ j := by have := S.Lpos; positivity
  have hLβ : 0 ≤ ((S.L : ℝ) ^ j) ^ β := Real.rpow_nonneg hLj.le _
  have hsup0 : 0 ≤ sup1On S X H := supOn_nonneg fun _ => norm_nonneg _
  have hgrad0 : 0 ≤ supGradOn S X U H := supOn_nonneg fun _ => norm_nonneg _
  -- the gradient is linear in the field
  have hgl : ∀ (q : Fin 4 × Fin 4) (x : Site (SequenceAverages.N0 S)),
      Transports.gradU (aC S) U H' q x = Transports.gradU (aC S) U H q x + Transports.gradU (aC S) U D q x :=
    fun q x => by
      simp only [Transports.gradU, Dfw, hH', Pi.add_apply]
      rw [Ad_add, ← smul_add]
      congr 1
      abel
  have hgD : ∀ (q : Fin 4 × Fin 4) (x : Site (SequenceAverages.N0 S)),
      ‖Transports.gradU (aC S) U D q x‖ ≤ 2 / a0 S * ‖D‖ := fun q x => norm_Dfw_le hU D q.1 q.2 x
  refine ⟨?_, ?_, ?_⟩
  · -- the supremum
    have hs : sup1On S X H' ≤ sup1On S X H + ‖D‖ :=
      (supOn_le_iff (by positivity)).2 fun q hq => by
        have h1 : ‖H q.1 q.2‖ ≤ sup1On S X H :=
          le_supOn (P := fun q : Fin 4 × Site (SequenceAverages.N0 S) => q.2 ∈ bondsOf (fineSet S X) q.1)
            (f := fun q => ‖H q.1 q.2‖) hq
        have h2 : ‖D q.1 q.2‖ ≤ ‖D‖ := (norm_le_pi_norm (D q.1) _).trans (norm_le_pi_norm D q.1)
        show ‖H' q.1 q.2‖ ≤ _
        rw [hH']
        exact (norm_add_le _ _).trans (by linarith)
    have hK : sp S.L S.k j * ‖D‖ ≤ fbConst S j β * ‖D‖ := by
      refine mul_le_mul_of_nonneg_right ?_ hDn
      unfold fbConst
      have : 0 ≤ sp S.L S.k j ^ 2 * (2 / a0 S) * (1 + 2 * ((S.L : ℝ) ^ j) ^ β) := by positivity
      linarith
    have := hF.sup
    nlinarith
  · -- the gradient
    have hs : supGradOn S X U H' ≤ supGradOn S X U H + 2 / a0 S * ‖D‖ :=
      (supOn_le_iff (by positivity)).2 fun q hq => by
        have h1 : ‖Transports.gradU (aC S) U H (q.1, q.2.1) q.2.2‖ ≤ supGradOn S X U H :=
          le_supOn (P := fun q : Fin 4 × Fin 4 × Site (SequenceAverages.N0 S) => PlaqIn (fineSet S X) q.1 q.2.1 q.2.2)
            (f := fun q => ‖Transports.gradU (aC S) U H (q.1, q.2.1) q.2.2‖) hq
        show ‖Transports.gradU (aC S) U H' (q.1, q.2.1) q.2.2‖ ≤ _
        rw [hgl]
        exact (norm_add_le _ _).trans (by linarith [hgD (q.1, q.2.1) q.2.2])
    have hK : sp S.L S.k j ^ 2 * (2 / a0 S * ‖D‖) ≤ fbConst S j β * ‖D‖ := by
      unfold fbConst
      have h1 : sp S.L S.k j ^ 2 * (2 / a0 S) ≤ sp S.L S.k j ^ 2 * (2 / a0 S) * (1 + 2 * ((S.L : ℝ) ^ j) ^ β) :=
        le_mul_of_one_le_right (by positivity) (by linarith)
      nlinarith
    have := hF.grad
    nlinarith
  · -- the Hölder number
    have hs : holderGradOn S X j U β H' ≤ holderGradOn S X j U β H + ((S.L : ℝ) ^ j) ^ β * (2 * (2 / a0 S * ‖D‖)) := by
      have hh0 : 0 ≤ holderGradOn S X j U β H := by
        unfold holderGradOn holderNormOn
        refine Real.sSup_nonneg fun t ht => ?_
        obtain ⟨_, x, x', _, _, _, _, _, rfl⟩ := ht
        exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (norm_nonneg _)
      refine (holderNormOn_le_iff (by positivity)).2 fun q x x' γ hP hne hd hγ => ?_
      have hfin := (Transports.holderTerms_finite (L := S.L) (j := j) (U := U) (β := β)
        (f := Transports.gradU (aC S) U H)).subset (holderTermsOn_subset S.L j U β _
          (fun q x x' => pairBox S (squareOffsets q.1 q.2) (squareOffsets_nonempty _ _) x x' ⊆ X))
      have hterm : ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ j) ^ (-β) *
          ‖Ad (U.hol γ) (Transports.gradU (aC S) U H q x') - Transports.gradU (aC S) U H q x‖ ≤
          holderGradOn S X j U β H :=
        le_csSup hfin.bddAbove ⟨q, x, x', γ, hP, hne, hd, hγ, rfl⟩
      have hd1 : (1 : ℝ) ≤ Blocks.d1 x x' := by
        have : 0 < Blocks.d1 x x' := by
          by_contra h0
          push Not at h0
          exact hne (Transports.eq_of_d1_eq_zero (by omega))
        exact_mod_cast this
      have hq0 : 0 < (Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ j := by positivity
      have hpow : ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ j) ^ (-β) ≤ ((S.L : ℝ) ^ j) ^ β := by
        rw [Real.rpow_neg hq0.le, ← Real.inv_rpow hq0.le, inv_div]
        exact Real.rpow_le_rpow (by positivity) (div_le_self hLj.le hd1) hβ
      have hholG : U.hol γ ∈ G.carrier := WalkFamilies.hol_mem_G G fun t _ => by
        unfold Config.val
        split_ifs
        · exact hU _ _
        · exact G.carrier.inv_mem (hU _ _)
      have hdiff : ‖Ad (U.hol γ) (Transports.gradU (aC S) U H' q x') - Transports.gradU (aC S) U H' q x‖ ≤
          ‖Ad (U.hol γ) (Transports.gradU (aC S) U H q x') - Transports.gradU (aC S) U H q x‖ +
            2 * (2 / a0 S * ‖D‖) := by
        rw [hgl, hgl, Ad_add]
        have e : Ad (U.hol γ) (Transports.gradU (aC S) U H q x') + Ad (U.hol γ) (Transports.gradU (aC S) U D q x') -
            (Transports.gradU (aC S) U H q x + Transports.gradU (aC S) U D q x) =
            (Ad (U.hol γ) (Transports.gradU (aC S) U H q x') - Transports.gradU (aC S) U H q x) +
              (Ad (U.hol γ) (Transports.gradU (aC S) U D q x') - Transports.gradU (aC S) U D q x) := by abel
        rw [e]
        refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
        refine (norm_sub_le _ _).trans ?_
        rw [SmallPlaquettes.norm_Ad_unitary G hholG]
        linarith [hgD q x', hgD q x]
      have hr0 : 0 ≤ ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ j) ^ (-β) := Real.rpow_nonneg hq0.le _
      calc ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ j) ^ (-β) *
            ‖Ad (U.hol γ) (Transports.gradU (aC S) U H' q x') - Transports.gradU (aC S) U H' q x‖
          ≤ ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ j) ^ (-β) *
            (‖Ad (U.hol γ) (Transports.gradU (aC S) U H q x') - Transports.gradU (aC S) U H q x‖ +
              2 * (2 / a0 S * ‖D‖)) := mul_le_mul_of_nonneg_left hdiff hr0
        _ ≤ holderGradOn S X j U β H + ((S.L : ℝ) ^ j) ^ β * (2 * (2 / a0 S * ‖D‖)) := by
            rw [mul_add]
            exact add_le_add hterm (mul_le_mul_of_nonneg_right hpow (by positivity))
    have hK : sp S.L S.k j ^ 2 * (((S.L : ℝ) ^ j) ^ β * (2 * (2 / a0 S * ‖D‖))) ≤ fbConst S j β * ‖D‖ := by
      unfold fbConst
      have : 0 ≤ sp S.L S.k j * ‖D‖ := by positivity
      have e : sp S.L S.k j ^ 2 * (((S.L : ℝ) ^ j) ^ β * (2 * (2 / a0 S * ‖D‖))) =
          sp S.L S.k j ^ 2 * (2 / a0 S) * (2 * ((S.L : ℝ) ^ j) ^ β) * ‖D‖ := by ring
      rw [e]
      have h2 : 0 ≤ sp S.L S.k j ^ 2 * (2 / a0 S) * ‖D‖ := by positivity
      nlinarith
    have := hF.holder
    nlinarith

end RetainedSmallField
end CoreLean
