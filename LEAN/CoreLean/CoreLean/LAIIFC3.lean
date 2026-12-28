module

public import CoreLean.DT2
public import Mathlib.MeasureTheory.Integral.TorusIntegral

@[expose] public section

/-! # The bounds of a field on a domain at a nearby field, for any configuration

The three numbers of `FieldBounds` are seminorms in the field, built from finitely many linear expressions in it: the
values on the bonds, the covariant differences `a₀⁻¹(Ad_{U(b)}𝓗(x + e_μ) − 𝓗(x))`, and the transported differences
`Ad_{U(γ)}∇𝓗(x') − ∇𝓗(x)` along the shortest paths `γ` of length at most `L^j`. For any configuration `U` (not only a gauge
field) the conjugations by its values and by its transports along the paths of length at most `L^j` are bounded by one
number `K ≥ 1`, the lattice being finite (`exists_Ad_bound`). So the bounds at `η` for `𝓗` give those at
`η + K_j(K)‖𝓗' − 𝓗‖` for `𝓗'`, with `K_j(K) ≔ a_j + a_j²((1 + K)/a₀)(1 + (1 + K)L^{jβ})` (`FieldBounds.of_near_K`); for
`K = 1` this is `FieldBounds.of_near`. This gives the openness needed to pass from differentiability at the fields with
`FieldBounds` to analyticity.
* `adConst`, `norm_Ad_le_adConst`, `exists_Ad_bound`, `fbConstK`, `norm_Dfw_le_K`, `FieldBounds.of_near_K`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The bound `‖W‖‖W⁻¹‖` of the conjugation by `W`. -/
def adConst (W : (Matrix (Fin N) (Fin N) ℂ)ˣ) : ℝ := ‖(W : Mat)‖ * ‖((W⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat)‖

lemma adConst_nonneg (W : (Matrix (Fin N) (Fin N) ℂ)ˣ) : 0 ≤ adConst W := by unfold adConst; positivity

lemma norm_Ad_le_adConst (W : (Matrix (Fin N) (Fin N) ℂ)ˣ) (Z : Mat) : ‖Ad W Z‖ ≤ adConst W * ‖Z‖ := by
  unfold Ad adConst
  have h1 := norm_mul_le ((W : Mat) * Z) ((W⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat)
  have h2 := norm_mul_le (W : Mat) Z
  have h3 := mul_le_mul_of_nonneg_right h2 (norm_nonneg ((W⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat))
  calc ‖(W : Mat) * Z * ((W⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat)‖
      ≤ ‖(W : Mat) * Z‖ * ‖((W⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat)‖ := h1
    _ ≤ ‖(W : Mat)‖ * ‖Z‖ * ‖((W⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat)‖ := h3
    _ = ‖(W : Mat)‖ * ‖((W⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat)‖ * ‖Z‖ := by ring

/-- **The conjugations by the values of a configuration and by its transports along the paths of length at most `m` are
bounded by one number `K ≥ 1`.** -/
lemma exists_Ad_bound {n : ℕ} [NeZero n] (U : Config N n) (m : ℕ) :
    ∃ K : ℝ, 1 ≤ K ∧ (∀ μ x (Z : Mat), ‖Ad (U μ x) Z‖ ≤ K * ‖Z‖) ∧
      ∀ γ : List (Bond n), γ.length ≤ m → ∀ Z : Mat, ‖Ad (U.hol γ) Z‖ ≤ K * ‖Z‖ := by
  classical
  have hfin := List.finite_length_le (Bond n) m
  set K : ℝ := 1 + ∑ μ : Fin 4, ∑ x : Site n, adConst (U μ x) + ∑ γ ∈ hfin.toFinset, adConst (U.hol γ) with hK
  have hA : 0 ≤ ∑ μ : Fin 4, ∑ x : Site n, adConst (U μ x) :=
    Finset.sum_nonneg fun μ _ => Finset.sum_nonneg fun x _ => adConst_nonneg _
  have hB : 0 ≤ ∑ γ ∈ hfin.toFinset, adConst (U.hol γ) := Finset.sum_nonneg fun γ _ => adConst_nonneg _
  refine ⟨K, by linarith only [hA, hB], fun μ x Z => ?_, fun γ hγ Z => ?_⟩
  · have h1 : adConst (U μ x) ≤ ∑ x' : Site n, adConst (U μ x') :=
      Finset.single_le_sum (f := fun x' => adConst (U μ x')) (fun x' _ => adConst_nonneg _) (Finset.mem_univ x)
    have h2 : ∑ x' : Site n, adConst (U μ x') ≤ ∑ μ' : Fin 4, ∑ x' : Site n, adConst (U μ' x') :=
      Finset.single_le_sum (f := fun μ' => ∑ x' : Site n, adConst (U μ' x'))
        (fun μ' _ => Finset.sum_nonneg fun x' _ => adConst_nonneg _) (Finset.mem_univ μ)
    have hle : adConst (U μ x) ≤ K := by linarith only [h1, h2, hB]
    exact (norm_Ad_le_adConst _ Z).trans (mul_le_mul_of_nonneg_right hle (norm_nonneg Z))
  · have h1 : adConst (U.hol γ) ≤ ∑ γ' ∈ hfin.toFinset, adConst (U.hol γ') :=
      Finset.single_le_sum (f := fun γ' => adConst (U.hol γ')) (fun γ' _ => adConst_nonneg _)
        (hfin.mem_toFinset.2 hγ)
    have hle : adConst (U.hol γ) ≤ K := by linarith only [h1, hA]
    exact (norm_Ad_le_adConst _ Z).trans (mul_le_mul_of_nonneg_right hle (norm_nonneg Z))

/-- **The constant `K_j(K)`** (see the module documentation). -/
def fbConstK (K : ℝ) (S : SeqDom) (j : ℕ) (β : ℝ) : ℝ :=
  sp S.L S.k j + sp S.L S.k j ^ 2 * ((1 + K) / a0 S) * (1 + (1 + K) * ((S.L : ℝ) ^ j) ^ β)

lemma fbConstK_nonneg {K : ℝ} (hK : 0 ≤ K) (S : SeqDom) (j : ℕ) (β : ℝ) : 0 ≤ fbConstK K S j β := by
  unfold fbConstK
  have := Lattices.sp_pos (k := S.k) S.Lpos j
  have := a0_pos S
  have : 0 ≤ ((S.L : ℝ) ^ j) ^ β := Real.rpow_nonneg (by positivity) _
  positivity

/-- `|∇_{U,μ}A_ν(x)| ≤ ((1 + K)/a₀)‖A‖` if the conjugations by the values of `U` are bounded by `K`. -/
lemma norm_Dfw_le_K {S : SeqDom} {U : Config N (SequenceAverages.N0 S)} {K : ℝ}
    (hAdU : ∀ μ x (Z : Mat), ‖Ad (U μ x) Z‖ ≤ K * ‖Z‖) (A : Form1 N (SequenceAverages.N0 S)) (μ ν : Fin 4)
    (x : Site (SequenceAverages.N0 S)) : ‖Dfw (aC S) U μ (A ν) x‖ ≤ (1 + K) / a0 S * ‖A‖ := by
  have ha := a0_pos S
  have h1 : ‖A ν (x + unit _ μ)‖ ≤ ‖A‖ := (norm_le_pi_norm (A ν) _).trans (norm_le_pi_norm A ν)
  have h2 : ‖A ν x‖ ≤ ‖A‖ := (norm_le_pi_norm (A ν) _).trans (norm_le_pi_norm A ν)
  have hK0 : 0 ≤ K := by
    have h := hAdU μ x 1
    have e : Ad (U μ x) (1 : Mat) = 1 := by unfold Ad; simp
    rw [e] at h
    have hn1 : (0 : ℝ) < ‖(1 : Mat)‖ := norm_pos_iff.2 one_ne_zero
    by_contra hneg
    push Not at hneg
    have : K * ‖(1 : Mat)‖ < 0 := mul_neg_of_neg_of_pos hneg hn1
    linarith only [h, this, hn1]
  unfold Dfw
  rw [norm_smul, norm_inv]
  have hn : ‖aC S‖ = a0 S := by
    show ‖((a0 S : ℝ) : ℂ)‖ = a0 S
    rw [Complex.norm_real, Real.norm_of_nonneg ha.le]
  rw [hn]
  have h4 := hAdU μ x (A ν (x + unit _ μ))
  have h5 : K * ‖A ν (x + unit _ μ)‖ ≤ K * ‖A‖ := mul_le_mul_of_nonneg_left h1 hK0
  have h3 : ‖Ad (U μ x) (A ν (x + unit _ μ)) - A ν x‖ ≤ (1 + K) * ‖A‖ := by
    refine (norm_sub_le _ _).trans ?_
    linarith only [h4, h5, h2]
  calc (a0 S)⁻¹ * ‖Ad (U μ x) (A ν (x + unit _ μ)) - A ν x‖ ≤ (a0 S)⁻¹ * ((1 + K) * ‖A‖) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = (1 + K) / a0 S * ‖A‖ := by ring

/-- **The bounds `FieldBounds` at a nearby field, for any configuration** (see the module documentation). -/
theorem FieldBounds.of_near_K {S : SeqDom} {X : Set (Tor (ellT S.L S.mT))} {j : ℕ}
    {U : Config N (SequenceAverages.N0 S)} {β h K : ℝ} {H H' : Form1 N (SequenceAverages.N0 S)} (hK1 : 1 ≤ K)
    (hAdU : ∀ μ x (Z : Mat), ‖Ad (U μ x) Z‖ ≤ K * ‖Z‖)
    (hAdγ : ∀ γ : List (Bond (SequenceAverages.N0 S)), γ.length ≤ S.L ^ j → ∀ Z : Mat, ‖Ad (U.hol γ) Z‖ ≤ K * ‖Z‖)
    (hβ : 0 ≤ β) (hF : FieldBounds S X j U β h H) :
    FieldBounds S X j U β (h + fbConstK K S j β * ‖H' - H‖) H' := by
  set D := H' - H with hD
  have hH' : H' = H + D := by rw [hD]; abel
  have hsp := Lattices.sp_pos (k := S.k) S.Lpos j
  have ha := a0_pos S
  have hDn := norm_nonneg D
  have hK0 : 0 ≤ K := by linarith only [hK1]
  have hLj : (0 : ℝ) < (S.L : ℝ) ^ j := by have := S.Lpos; positivity
  have hLβ : 0 ≤ ((S.L : ℝ) ^ j) ^ β := Real.rpow_nonneg hLj.le _
  have hc0 : 0 ≤ (1 + K) / a0 S := by positivity
  set c := (1 + K) / a0 S with hcdef
  -- the gradient is linear in the field
  have hgl : ∀ (q : Fin 4 × Fin 4) (x : Site (SequenceAverages.N0 S)),
      Transports.gradU (aC S) U H' q x = Transports.gradU (aC S) U H q x + Transports.gradU (aC S) U D q x :=
    fun q x => by
      simp only [Transports.gradU, Dfw, hH', Pi.add_apply]
      rw [Ad_add, ← smul_add]
      congr 1
      abel
  have hgD : ∀ (q : Fin 4 × Fin 4) (x : Site (SequenceAverages.N0 S)),
      ‖Transports.gradU (aC S) U D q x‖ ≤ c * ‖D‖ := fun q x => norm_Dfw_le_K hAdU D q.1 q.2 x
  -- the three parts of `K_j(K)‖D‖`
  have hcD : 0 ≤ c * ‖D‖ := mul_nonneg hc0 hDn
  have hspc : 0 ≤ sp S.L S.k j ^ 2 * c := by positivity
  have e1 : fbConstK K S j β * ‖D‖ = sp S.L S.k j * ‖D‖ + sp S.L S.k j ^ 2 * (c * ‖D‖) +
      sp S.L S.k j ^ 2 * (((S.L : ℝ) ^ j) ^ β * ((1 + K) * (c * ‖D‖))) := by
    rw [fbConstK, ← hcdef]; ring
  have p1 : 0 ≤ sp S.L S.k j * ‖D‖ := mul_nonneg hsp.le hDn
  have p2 : 0 ≤ sp S.L S.k j ^ 2 * (c * ‖D‖) := mul_nonneg (by positivity) hcD
  have p3 : 0 ≤ sp S.L S.k j ^ 2 * (((S.L : ℝ) ^ j) ^ β * ((1 + K) * (c * ‖D‖))) := by positivity
  refine ⟨?_, ?_, ?_⟩
  · -- the supremum
    have hs : sup1On S X H' ≤ sup1On S X H + ‖D‖ := by
      have hsup0 : 0 ≤ sup1On S X H := supOn_nonneg fun _ => norm_nonneg _
      refine (supOn_le_iff (by positivity)).2 fun q hq => ?_
      have h1 : ‖H q.1 q.2‖ ≤ sup1On S X H :=
        le_supOn (P := fun q : Fin 4 × Site (SequenceAverages.N0 S) => q.2 ∈ bondsOf (fineSet S X) q.1)
          (f := fun q => ‖H q.1 q.2‖) hq
      have h2 : ‖D q.1 q.2‖ ≤ ‖D‖ := (norm_le_pi_norm (D q.1) _).trans (norm_le_pi_norm D q.1)
      show ‖H' q.1 q.2‖ ≤ _
      rw [hH']
      exact (norm_add_le _ _).trans (by linarith only [h1, h2])
    have h1 := mul_le_mul_of_nonneg_left hs hsp.le
    have h2 := hF.sup
    show sp S.L S.k j * sup1On S X H' ≤ _
    rw [e1]
    linarith only [h1, h2, p2, p3]
  · -- the gradient
    have hgrad0 : 0 ≤ supGradOn S X U H := supOn_nonneg fun _ => norm_nonneg _
    have hs : supGradOn S X U H' ≤ supGradOn S X U H + c * ‖D‖ :=
      (supOn_le_iff (by positivity)).2 fun q hq => by
        have h1 : ‖Transports.gradU (aC S) U H (q.1, q.2.1) q.2.2‖ ≤ supGradOn S X U H :=
          le_supOn (P := fun q : Fin 4 × Fin 4 × Site (SequenceAverages.N0 S) => PlaqIn (fineSet S X) q.1 q.2.1 q.2.2)
            (f := fun q => ‖Transports.gradU (aC S) U H (q.1, q.2.1) q.2.2‖) hq
        show ‖Transports.gradU (aC S) U H' (q.1, q.2.1) q.2.2‖ ≤ _
        rw [hgl]
        exact (norm_add_le _ _).trans (by linarith only [h1, hgD (q.1, q.2.1) q.2.2])
    have h1 := mul_le_mul_of_nonneg_left hs (by positivity : (0 : ℝ) ≤ sp S.L S.k j ^ 2)
    have h2 := hF.grad
    show sp S.L S.k j ^ 2 * supGradOn S X U H' ≤ _
    rw [e1]
    linarith only [h1, h2, p1, p3]
  · -- the Hölder number
    have hh0 : 0 ≤ holderGradOn S X j U β H := by
      unfold holderGradOn holderNormOn
      refine Real.sSup_nonneg fun t ht => ?_
      obtain ⟨_, x, x', _, _, _, _, _, rfl⟩ := ht
      exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (norm_nonneg _)
    have hs : holderGradOn S X j U β H' ≤ holderGradOn S X j U β H +
        ((S.L : ℝ) ^ j) ^ β * ((1 + K) * (c * ‖D‖)) := by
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
      have hlen : γ.length ≤ S.L ^ j := by rw [hγ.2.2]; exact hd
      have hAd1 := hAdγ γ hlen (Transports.gradU (aC S) U D q x')
      have hAd2 : K * ‖Transports.gradU (aC S) U D q x'‖ ≤ K * (c * ‖D‖) :=
        mul_le_mul_of_nonneg_left (hgD q x') hK0
      have hdiff : ‖Ad (U.hol γ) (Transports.gradU (aC S) U H' q x') - Transports.gradU (aC S) U H' q x‖ ≤
          ‖Ad (U.hol γ) (Transports.gradU (aC S) U H q x') - Transports.gradU (aC S) U H q x‖ +
            (1 + K) * (c * ‖D‖) := by
        rw [hgl, hgl, Ad_add]
        have e : Ad (U.hol γ) (Transports.gradU (aC S) U H q x') + Ad (U.hol γ) (Transports.gradU (aC S) U D q x') -
            (Transports.gradU (aC S) U H q x + Transports.gradU (aC S) U D q x) =
            (Ad (U.hol γ) (Transports.gradU (aC S) U H q x') - Transports.gradU (aC S) U H q x) +
              (Ad (U.hol γ) (Transports.gradU (aC S) U D q x') - Transports.gradU (aC S) U D q x) := by abel
        rw [e]
        refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
        refine (norm_sub_le _ _).trans ?_
        linarith only [hAd1, hAd2, hgD q x]
      have hr0 : 0 ≤ ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ j) ^ (-β) := Real.rpow_nonneg hq0.le _
      have hKc : 0 ≤ (1 + K) * (c * ‖D‖) := mul_nonneg (by linarith only [hK0]) hcD
      calc ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ j) ^ (-β) *
            ‖Ad (U.hol γ) (Transports.gradU (aC S) U H' q x') - Transports.gradU (aC S) U H' q x‖
          ≤ ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ j) ^ (-β) *
            (‖Ad (U.hol γ) (Transports.gradU (aC S) U H q x') - Transports.gradU (aC S) U H q x‖ +
              (1 + K) * (c * ‖D‖)) := mul_le_mul_of_nonneg_left hdiff hr0
        _ ≤ holderGradOn S X j U β H + ((S.L : ℝ) ^ j) ^ β * ((1 + K) * (c * ‖D‖)) := by
            rw [mul_add]
            exact add_le_add hterm (mul_le_mul_of_nonneg_right hpow hKc)
    have h1 := mul_le_mul_of_nonneg_left hs (by positivity : (0 : ℝ) ≤ sp S.L S.k j ^ 2)
    have h2 := hF.holder
    show sp S.L S.k j ^ 2 * holderGradOn S X j U β H' ≤ _
    rw [e1]
    linarith only [h1, h2, p1, p2]

end RetainedSmallField
end CoreLean
