module

public import CoreLean.LAIIFC3
public import CoreLean.FieldBoundsCongr

@[expose] public section

/-! # `FieldBounds` at a nearby configuration

BALABAN_CORE.tex, proof of `prop:localised-action`, "(ii): holomorphy": the bounds `eq:cube-field` of a field read at a
configuration `U` are read at a nearby configuration `U'` with a small loss. The bounds read the configuration only through
the conjugations by its values (the covariant differences `∇_U`) and by its transports along the short paths (the Hölder
quotients); if these conjugations change by at most `ε` in operator norm and those of `U` are bounded by `K`, the three
numbers change by at most `a_j‖H‖·0`, `a_j²ε‖H‖/a₀`, and `a_j²(L^j)^β(2 + 2K)ε‖H‖/a₀`
(`FieldBounds.of_near_config`, with the constant `cfgConstK`). The bounds read the field only at the bonds of `X`
(`sup1On_congr`, `supGradOn_congr`, `holderGradOn_congr`), so `‖H‖` may be replaced by its supremum on the bonds of `X`,
at most `h/a_j` (`FieldBounds.of_near_config_loc`).
* `cfgConstK`, `cfgConstK_nonneg`, `FieldBounds.of_near_config`, `FieldBounds.of_near_config_loc`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete RetainedVariational

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The constant of the loss at a nearby configuration: `a_j²(1 + (L^j)^β(2 + 2K))/a₀`. -/
def cfgConstK (K : ℝ) (S : SeqDom) (j : ℕ) (β : ℝ) : ℝ :=
  sp S.L S.k j ^ 2 / a0 S * (1 + ((S.L : ℝ) ^ j) ^ β * (2 + 2 * K))

omit [NeZero N] in
lemma cfgConstK_nonneg {K : ℝ} (hK : 0 ≤ K) (S : SeqDom) (j : ℕ) (β : ℝ) : 0 ≤ cfgConstK K S j β := by
  unfold cfgConstK
  have := Lattices.sp_pos (k := S.k) S.Lpos j
  have := a0_pos S
  have : 0 ≤ ((S.L : ℝ) ^ j) ^ β := Real.rpow_nonneg (by have := S.Lpos; positivity) _
  positivity

/-- **`FieldBounds` at a nearby configuration** (see the module documentation). -/
theorem FieldBounds.of_near_config {S : SeqDom} {X : Set (Tor (ellT S.L S.mT))} {j : ℕ}
    {U U' : Config N (SequenceAverages.N0 S)} {β h K ε : ℝ} {H : Form1 N (SequenceAverages.N0 S)} (hK1 : 1 ≤ K)
    (hε : 0 ≤ ε) (hAdU : ∀ μ x (Z : Mat), ‖Ad (U μ x) Z‖ ≤ K * ‖Z‖)
    (hAdγ' : ∀ γ : List (Bond (SequenceAverages.N0 S)), γ.length ≤ S.L ^ j → ∀ Z : Mat,
      ‖Ad (U'.hol γ) Z‖ ≤ K * ‖Z‖)
    (hdU : ∀ μ x (Z : Mat), ‖Ad (U' μ x) Z - Ad (U μ x) Z‖ ≤ ε * ‖Z‖)
    (hdγ : ∀ γ : List (Bond (SequenceAverages.N0 S)), γ.length ≤ S.L ^ j → ∀ Z : Mat,
      ‖Ad (U'.hol γ) Z - Ad (U.hol γ) Z‖ ≤ ε * ‖Z‖)
    (hβ : 0 ≤ β) (hF : FieldBounds S X j U β h H) :
    FieldBounds S X j U' β (h + cfgConstK K S j β * (ε * ‖H‖)) H := by
  have hsp := Lattices.sp_pos (k := S.k) S.Lpos j
  have ha := a0_pos S
  have hHn := norm_nonneg H
  have hK0 : 0 ≤ K := by linarith only [hK1]
  have hLj : (0 : ℝ) < (S.L : ℝ) ^ j := by have := S.Lpos; positivity
  have hLβ : 0 ≤ ((S.L : ℝ) ^ j) ^ β := Real.rpow_nonneg hLj.le _
  have hεH : 0 ≤ ε * ‖H‖ := mul_nonneg hε hHn
  set e := ε * ‖H‖ / a0 S with hedef
  have he0 : 0 ≤ e := div_nonneg hεH ha.le
  have hn : ‖aC S‖ = a0 S := by
    show ‖((a0 S : ℝ) : ℂ)‖ = a0 S
    rw [Complex.norm_real, Real.norm_of_nonneg ha.le]
  -- the covariant differences at the two configurations differ by at most `ε‖H‖/a₀`
  have hgd : ∀ (q : Fin 4 × Fin 4) (x : Site (SequenceAverages.N0 S)),
      ‖Transports.gradU (aC S) U' H q x - Transports.gradU (aC S) U H q x‖ ≤ e := fun q x => by
    simp only [Transports.gradU, Dfw]
    rw [← smul_sub, norm_smul, norm_inv, hn]
    have e1 : Ad (U' q.1 x) (H q.2 (x + unit _ q.1)) - H q.2 x - (Ad (U q.1 x) (H q.2 (x + unit _ q.1)) - H q.2 x) =
        Ad (U' q.1 x) (H q.2 (x + unit _ q.1)) - Ad (U q.1 x) (H q.2 (x + unit _ q.1)) := by abel
    rw [e1]
    have h1 := hdU q.1 x (H q.2 (x + unit _ q.1))
    have h2 : ‖H q.2 (x + unit _ q.1)‖ ≤ ‖H‖ := (norm_le_pi_norm (H q.2) _).trans (norm_le_pi_norm H q.2)
    have h3 : ε * ‖H q.2 (x + unit _ q.1)‖ ≤ ε * ‖H‖ := mul_le_mul_of_nonneg_left h2 hε
    rw [hedef, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (h1.trans h3) (by positivity)
  have hgU : ∀ (q : Fin 4 × Fin 4) (x : Site (SequenceAverages.N0 S)),
      ‖Transports.gradU (aC S) U H q x‖ ≤ (1 + K) / a0 S * ‖H‖ := fun q x => norm_Dfw_le_K hAdU H q.1 q.2 x
  -- the three parts of the loss
  have e1 : cfgConstK K S j β * (ε * ‖H‖) = sp S.L S.k j ^ 2 * e +
      sp S.L S.k j ^ 2 * (((S.L : ℝ) ^ j) ^ β * ((2 + 2 * K) * e)) := by
    rw [cfgConstK, hedef]; field_simp
  have p2 : 0 ≤ sp S.L S.k j ^ 2 * e := mul_nonneg (by positivity) he0
  have p3 : 0 ≤ sp S.L S.k j ^ 2 * (((S.L : ℝ) ^ j) ^ β * ((2 + 2 * K) * e)) := by positivity
  refine ⟨?_, ?_, ?_⟩
  · -- the supremum does not read the configuration
    have h2 := hF.sup
    show sp S.L S.k j * sup1On S X H ≤ _
    rw [e1]
    linarith only [h2, p2, p3]
  · -- the gradient
    have hgrad0 : 0 ≤ supGradOn S X U H := supOn_nonneg fun _ => norm_nonneg _
    have hs : supGradOn S X U' H ≤ supGradOn S X U H + e :=
      (supOn_le_iff (by positivity)).2 fun q hq => by
        have h1 : ‖Transports.gradU (aC S) U H (q.1, q.2.1) q.2.2‖ ≤ supGradOn S X U H :=
          le_supOn (P := fun q : Fin 4 × Fin 4 × Site (SequenceAverages.N0 S) => PlaqIn (fineSet S X) q.1 q.2.1 q.2.2)
            (f := fun q => ‖Transports.gradU (aC S) U H (q.1, q.2.1) q.2.2‖) hq
        show ‖Transports.gradU (aC S) U' H (q.1, q.2.1) q.2.2‖ ≤ _
        have h2 := hgd (q.1, q.2.1) q.2.2
        have h3 := norm_le_insert' (Transports.gradU (aC S) U' H (q.1, q.2.1) q.2.2)
          (Transports.gradU (aC S) U H (q.1, q.2.1) q.2.2)
        linarith only [h1, h2, h3]
    have h1 := mul_le_mul_of_nonneg_left hs (by positivity : (0 : ℝ) ≤ sp S.L S.k j ^ 2)
    have h2 := hF.grad
    show sp S.L S.k j ^ 2 * supGradOn S X U' H ≤ _
    rw [e1]
    linarith only [h1, h2, p3]
  · -- the Hölder number
    have hh0 : 0 ≤ holderGradOn S X j U β H := by
      unfold holderGradOn holderNormOn
      refine Real.sSup_nonneg fun t ht => ?_
      obtain ⟨_, x, x', _, _, _, _, _, rfl⟩ := ht
      exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (norm_nonneg _)
    have hs : holderGradOn S X j U' β H ≤ holderGradOn S X j U β H +
        ((S.L : ℝ) ^ j) ^ β * ((2 + 2 * K) * e) := by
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
      -- the four differences
      set g' := Transports.gradU (aC S) U' H q x' with hg'
      set g := Transports.gradU (aC S) U H q x' with hg
      set f' := Transports.gradU (aC S) U' H q x with hf'
      set f := Transports.gradU (aC S) U H q x with hf
      have hsplit : Ad (U'.hol γ) g' - f' = (Ad (U.hol γ) g - f) + Ad (U'.hol γ) (g' - g) +
          (Ad (U'.hol γ) g - Ad (U.hol γ) g) - (f' - f) := by
        rw [Ad_sub]; abel
      have h1 : ‖Ad (U'.hol γ) (g' - g)‖ ≤ K * e :=
        (hAdγ' γ hlen (g' - g)).trans (mul_le_mul_of_nonneg_left (hgd q x') hK0)
      have h2 : ‖Ad (U'.hol γ) g - Ad (U.hol γ) g‖ ≤ (1 + K) * e := by
        refine (hdγ γ hlen g).trans ?_
        have hgb := hgU q x'
        have e2 : (1 + K) * e = (1 + K) / a0 S * ‖H‖ * ε := by rw [hedef]; field_simp
        rw [e2, mul_comm ε]
        exact mul_le_mul_of_nonneg_right hgb hε
      have h3 := hgd q x
      have hdiff : ‖Ad (U'.hol γ) g' - f'‖ ≤ ‖Ad (U.hol γ) g - f‖ + (2 + 2 * K) * e := by
        rw [hsplit]
        have t1 := norm_sub_le ((Ad (U.hol γ) g - f) + Ad (U'.hol γ) (g' - g) +
          (Ad (U'.hol γ) g - Ad (U.hol γ) g)) (f' - f)
        have t2 := norm_add_le ((Ad (U.hol γ) g - f) + Ad (U'.hol γ) (g' - g)) (Ad (U'.hol γ) g - Ad (U.hol γ) g)
        have t3 := norm_add_le (Ad (U.hol γ) g - f) (Ad (U'.hol γ) (g' - g))
        linarith only [t1, t2, t3, h1, h2, h3]
      have hr0 : 0 ≤ ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ j) ^ (-β) := Real.rpow_nonneg hq0.le _
      have hKe : 0 ≤ (2 + 2 * K) * e := mul_nonneg (by linarith only [hK0]) he0
      calc ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ j) ^ (-β) * ‖Ad (U'.hol γ) g' - f'‖
          ≤ ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ j) ^ (-β) * (‖Ad (U.hol γ) g - f‖ + (2 + 2 * K) * e) :=
            mul_le_mul_of_nonneg_left hdiff hr0
        _ ≤ holderGradOn S X j U β H + ((S.L : ℝ) ^ j) ^ β * ((2 + 2 * K) * e) := by
            rw [mul_add]
            exact add_le_add hterm (mul_le_mul_of_nonneg_right hpow hKe)
    have h1 := mul_le_mul_of_nonneg_left hs (by positivity : (0 : ℝ) ≤ sp S.L S.k j ^ 2)
    have h2 := hF.holder
    show sp S.L S.k j ^ 2 * holderGradOn S X j U' β H ≤ _
    rw [e1]
    linarith only [h1, h2, p2]

/-- **`FieldBounds` at a nearby configuration, with the loss read on `X`** (see the module documentation). -/
theorem FieldBounds.of_near_config_loc {S : SeqDom} {X : Set (Tor (ellT S.L S.mT))} {j : ℕ}
    {U U' : Config N (SequenceAverages.N0 S)} {β h K ε : ℝ} {H : Form1 N (SequenceAverages.N0 S)} (hK1 : 1 ≤ K)
    (hε : 0 ≤ ε) (hN : 2 * (S.L ^ j + 2) < SequenceAverages.N0 S)
    (hAdU : ∀ μ x (Z : Mat), ‖Ad (U μ x) Z‖ ≤ K * ‖Z‖)
    (hAdγ' : ∀ γ : List (Bond (SequenceAverages.N0 S)), γ.length ≤ S.L ^ j → ∀ Z : Mat,
      ‖Ad (U'.hol γ) Z‖ ≤ K * ‖Z‖)
    (hdU : ∀ μ x (Z : Mat), ‖Ad (U' μ x) Z - Ad (U μ x) Z‖ ≤ ε * ‖Z‖)
    (hdγ : ∀ γ : List (Bond (SequenceAverages.N0 S)), γ.length ≤ S.L ^ j → ∀ Z : Mat,
      ‖Ad (U'.hol γ) Z - Ad (U.hol γ) Z‖ ≤ ε * ‖Z‖)
    (hβ : 0 ≤ β) (hF : FieldBounds S X j U β h H) :
    FieldBounds S X j U' β (h + cfgConstK K S j β * (ε * (h / sp S.L S.k j))) H := by
  classical
  have hsp := Lattices.sp_pos (k := S.k) S.Lpos j
  set Ht : Form1 N (SequenceAverages.N0 S) := fun μ x => if x ∈ bondsOf (fineSet S X) μ then H μ x else 0 with hHt
  have hHH : ∀ μ x, x ∈ bondsOf (fineSet S X) μ → H μ x = Ht μ x := fun μ x hx => by simp [hHt, hx]
  have hsup0 : 0 ≤ sup1On S X H := supOn_nonneg fun _ => norm_nonneg _
  -- `‖H̃‖ ≤ sup_X ‖H‖ ≤ h/a_j`
  have hnorm : ‖Ht‖ ≤ sup1On S X H := by
    refine (pi_norm_le_iff_of_nonneg hsup0).2 fun μ => (pi_norm_le_iff_of_nonneg hsup0).2 fun x => ?_
    by_cases hx : x ∈ bondsOf (fineSet S X) μ
    · rw [← hHH μ x hx]
      exact le_supOn (P := fun q : Fin 4 × Site (SequenceAverages.N0 S) => q.2 ∈ bondsOf (fineSet S X) q.1)
        (f := fun q => ‖H q.1 q.2‖) (a := (μ, x)) hx
    · show ‖(if x ∈ bondsOf (fineSet S X) μ then H μ x else 0)‖ ≤ _
      simp only [hx, ite_false, norm_zero]
      exact hsup0
  have hsuph : sup1On S X H ≤ h / sp S.L S.k j := by
    rw [le_div_iff₀ hsp, mul_comm]; exact hF.sup
  have hFt : FieldBounds S X j U β h Ht :=
    ⟨by rw [← sup1On_congr hHH]; exact hF.sup, by rw [← supGradOn_congr hHH]; exact hF.grad,
      by rw [← holderGradOn_congr hN hHH]; exact hF.holder⟩
  have hn := FieldBounds.of_near_config hK1 hε hAdU hAdγ' hdU hdγ hβ hFt
  have hc0 : 0 ≤ cfgConstK K S j β := cfgConstK_nonneg (by linarith only [hK1]) S j β
  have hle : cfgConstK K S j β * (ε * ‖Ht‖) ≤ cfgConstK K S j β * (ε * (h / sp S.L S.k j)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hnorm.trans hsuph) hε) hc0
  have h1 := hn.sup
  have h2 := hn.grad
  have h3 := hn.holder
  refine ⟨?_, ?_, ?_⟩
  · rw [sup1On_congr hHH]; linarith only [h1, hle]
  · rw [supGradOn_congr hHH]; linarith only [h2, hle]
  · rw [holderGradOn_congr hN hHH]; linarith only [h3, hle]

end RetainedSmallField
end CoreLean
