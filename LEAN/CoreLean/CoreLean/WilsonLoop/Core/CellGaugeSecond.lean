module

public import CoreLean.WilsonLoop.Core.CellGauge
public import CoreLean.WilsonLoop.Core.PairQuadAdmissible

/-!
# The second entry in the linear gauge of a cell

Core `lem:cell-smooth`, "The linear gauge". Subtract the centre values of the
transformed forms. The correction to the rest is the sum of the differences
of the adjoint maps across the bonds in the divergence and the gradient.

## Main definitions

`adStep` measures the change of the adjoint action across a bond.
`SecondEntryForms.cellGauge` gives the transformed divergence, gradient and remainder.

## Main statements

`SecondEntryForms.cellGauge_eq` identifies their sum with the transformed second entry.
`IsSmoothPairRep.cellGauge_second` supplies the size bounds.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Transports LatticePaths

variable {N n : ℕ} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The difference of the two adjoint actions, in units of the fine spacing. -/
def adStep (a : ℂ) (Y : Form0 N n) (x y : Site n) (Z : Mat) : Mat :=
  a⁻¹ • (AdE (Y x) Z - AdE (Y y) Z)

variable [NeZero n]

/-- The forms `(K'', ψ'', p_g)` of Core `lem:cell-smooth`. The exponent `Y` may vary
arbitrarily for the algebraic identity. -/
def SecondEntryForms.cellGauge (a : ℂ) (Y : Form0 N n) (o : Site n)
    (F : SecondEntryForms N n) : SecondEntryForms N n where
  K μ ν x := AdE (Y x) (F.K μ ν x) - AdE (Y o) (F.K μ ν o)
  ψ x := AdE (Y x) (F.ψ x) - AdE (Y o) (F.ψ o)
  p μ x := (∑ ν, if ν ≠ μ then
      adStep a Y x (x - unit n ν) (F.K ν μ (x - unit n ν)) else 0) +
    adStep a Y x (x + unit n μ) (F.ψ (x + unit n μ)) + AdE (Y x) (F.p μ x)

variable {a : ℂ} {Y : Form0 N n} {F : SecondEntryForms N n}

omit [NeZero n] in
/-- The transformed divergence, gradient and rest sum to the transformed second entry
(Core `lem:cell-smooth`, "The linear gauge"). -/
theorem SecondEntryForms.cellGauge_eq (F : SecondEntryForms N n) (a : ℂ) (Y : Form0 N n)
    (o : Site n) (μ : Fin 4) (x : Site n) :
    Ds2 a 1 (F.cellGauge a Y o).K μ x + D0 a 1 (F.cellGauge a Y o).ψ μ x +
      (F.cellGauge a Y o).p μ x = AdE (Y x) (Ds2 a 1 F.K μ x + D0 a 1 F.ψ μ x + F.p μ x) := by
  have hK : Ds2 a 1 (F.cellGauge a Y o).K μ x +
      (∑ ν, if ν ≠ μ then adStep a Y x (x - unit n ν) (F.K ν μ (x - unit n ν)) else 0) =
        AdE (Y x) (Ds2 a 1 F.K μ x) := by
    rw [Ds2, Ds2, ← sum_add_distrib, map_sum]
    refine sum_congr rfl fun ν _ ↦ ?_
    by_cases e : ν = μ
    · simp [e]
    have he : (1 : Config N n).val ⟨x, ν, false⟩ = 1 := inv_one
    simp only [ite_eq_left e, Dbw, cellGauge, adStep, he, Ad_one, map_smul,
      map_sub, smul_sub]
    abel
  have hψ : D0 a 1 (F.cellGauge a Y o).ψ μ x +
      adStep a Y x (x + unit n μ) (F.ψ (x + unit n μ)) = AdE (Y x) (D0 a 1 F.ψ μ x) := by
    simp only [D0, Dfw, cellGauge, adStep, Pi.one_apply, Ad_one, map_smul, map_sub, smul_sub]
    abel
  rw [map_add, map_add, ← hK, ← hψ]
  change _ + (_ + _ + _) = _
  abel

omit [NeZero n] in
private theorem AdE_mem (hG : G.LieInput) {x : Site n} (hY : Y x ∈ G.lieC)
    {Z : Mat} (hZ : Z ∈ G.lieC) : AdE (Y x) Z ∈ G.lieC :=
  GaugeGroup.Ad_mem_lieC hG (Subgroup.subset_closure ⟨Y x, hY, rfl⟩) hZ

/-- The centred forms represent the gauged second entry at interior bonds, with the
same antisymmetry and Lie algebra constraints as in Core `def:smooth-pair`. -/
theorem SecondEntryForms.IsFormOf.cellGauge {X : Finset (Site n)} {J : bondsIn X → Mat}
    (H : F.IsFormOf G a 1 X J) (hG : G.LieInput) (hY : ∀ x ∈ X, Y x ∈ G.lieC)
    {o : Site n} (ho : ∀ μ ν, plaqCorners o μ ν ⊆ X) :
    (F.cellGauge a Y o).IsFormOf G a 1 X (fun b ↦ AdE (Y b.val.2) (J b)) := by
  have ho' := (plaqCorners_subset_iff.mp (ho 0 0)).1
  have hm {x y : Site n} (hx : x ∈ X) (hy : y ∈ X) {Z : Mat} (hZ : Z ∈ G.lieC) :
      adStep a Y x y Z ∈ G.lieC :=
    (G.lieCSubmodule hG).smul_mem _ ((G.lieCSubmodule hG).sub_mem
      (AdE_mem hG (hY x hx) hZ) (AdE_mem hG (hY y hy) hZ))
  constructor
  · intro x μ ν hx
    exact (G.lieCSubmodule hG).sub_mem
      (AdE_mem hG (hY x (plaqCorners_subset_iff.mp hx).1) (H.K_mem x μ ν hx))
      (AdE_mem hG (hY o ho') (H.K_mem o μ ν (ho μ ν)))
  · intro x μ ν hx
    simp only [SecondEntryForms.cellGauge, H.K_antisymm x μ ν hx,
      H.K_antisymm o μ ν (ho μ ν), map_neg]
    abel
  · intro x hx
    exact (G.lieCSubmodule hG).sub_mem (AdE_mem hG (hY x hx) (H.ψ_mem x hx))
      (AdE_mem hG (hY o ho') (H.ψ_mem o ho'))
  · intro b hb
    obtain ⟨hx, hy⟩ := mem_bondsIn.mp (innerBondsIn_subset_bondsIn X hb)
    refine (G.lieCSubmodule hG).add_mem ((G.lieCSubmodule hG).add_mem
      ((G.lieCSubmodule hG).sum_mem fun ν _ ↦ ?_) (hm hx hy (H.ψ_mem _ hy)))
      (AdE_mem hG (hY _ hx) (H.p_mem b hb))
    split_ifs with hν
    · have hp := (mem_innerBondsIn.mp hb ν hν).2
      exact hm hx (plaqCorners_subset_iff.mp hp).1 (H.K_mem _ _ _ hp)
    · exact (G.lieCSubmodule hG).zero_mem
  · intro b hb
    rw [H.eq b hb, SecondEntryForms.cellGauge_eq]

variable {S : Scales} {j R : ℕ} {o : Site S.size} {h t βd : ℝ}
  {C : Fin 4 → Matrix (Fin N) (Fin N) ℂ}

/-- On a small box, the difference of the exponents is an exponent based at the
first site. This gives the Lipschitz constant at all pairs of sites in (S3). -/
theorem linExp_sub_crdAt (hR : 2 * (4 * R + 1) < n) {o x y : Site n}
    (hx : x ∈ siteBox o R) (hy : y ∈ siteBox o R)
    (a : ℝ) (C : Fin 4 → Mat) :
    linExp a C (crdAt o) y - linExp a C (crdAt o) x = linExp a C (crdAt x) y := by
  rw [linExp, linExp, linExp, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  have he : crdAt x y i = crdAt o y i - crdAt o x i := by
    have h₁ : (crdAt o x i).natAbs ≤ R := dinf_le_iff.mp (mem_siteBox.mp hx) i
    have h₂ : (crdAt o y i).natAbs ≤ R := dinf_le_iff.mp (mem_siteBox.mp hy) i
    refine (ZMod.valMinAbs_spec _ _).mpr ⟨?_, ?_⟩
    · simp [crdAt]
    · constructor <;> omega
  rw [he, ← sub_smul]
  congr 1
  push_cast
  ring

variable [NeZero N]

private theorem norm_adStep_le {x y : Site S.size} {Z : Mat} {Y : Form0 N S.size}
    (hx : ‖Y x‖ ≤ 1 / 32) (hy : ‖Y y‖ ≤ 1 / 32)
    (hd : ‖Y y - Y x‖ ≤ (1 : ℝ) / S.L ^ j * (2 * (h * t)))
    (hZ : S.spacing j ^ 2 * ‖Z‖ ≤ h ^ 2 * t)
    (hh : 0 ≤ h) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    S.spacing j ^ 3 * ‖adStep (S.spacing 0) Y x y Z‖ ≤ 16 * h ^ 3 * t := by
  have ht₀ := ht.1
  have ha := S.spacing_pos 0
  have hj := S.spacing_pos j
  have hL := S.L_pos
  have hm : ‖(AdE (Y x) - AdE (Y y)) Z‖ ≤
      8 * (1 / (S.L : ℝ) ^ j * (2 * (h * t))) * ‖Z‖ := by
    rw [norm_sub_rev] at hd
    exact ((AdE (Y x) - AdE (Y y)).le_opNorm Z).trans
      (mul_le_mul_of_nonneg_right ((norm_AdE_sub_le hy hx).trans
        (mul_le_mul_of_nonneg_left hd (by norm_num))) (norm_nonneg _))
  rw [adStep, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg ha.le]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm (by positivity))
    (by positivity)).trans ?_
  calc
    _ = 16 * h * t * (S.spacing j ^ 2 * ‖Z‖) := by
      rw [S.spacing_eq_pow_mul j]
      field_simp
      ring
    _ ≤ 16 * h * t * (h ^ 2 * t) := by gcongr
    _ = 16 * h ^ 3 * t * t := by ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) ht.2

private theorem norm_centredAd_sub_le {x y : Site S.size} {Z : Form0 N S.size}
    {Y : Form0 N S.size} {r : ℝ}
    (hx : ‖Y x‖ ≤ 1 / 32) (hy : ‖Y y‖ ≤ 1 / 32)
    (hd : ‖Y y - Y x‖ ≤ r * (2 * (h * t)))
    (hZ : S.spacing j ^ 2 * ‖Z x‖ ≤ h ^ 2 * t)
    (hΔ : S.spacing j ^ 2 * ‖Z y - Z x‖ ≤ 2 * h ^ (2 + βd) * t * r ^ βd)
    (hh : 0 ≤ h) (ht : t ∈ Set.Icc (0 : ℝ) 1) (hr : 0 ≤ r) :
    S.spacing j ^ 2 * ‖AdE (Y y) (Z y) - AdE (Y x) (Z x)‖ ≤
      4 * h ^ (2 + βd) * t * r ^ βd + 16 * r * h ^ 3 * t := by
  have ht₀ := ht.1
  have h₁ := norm_AdE_apply_le (hy.trans (by norm_num)) (Z y - Z x)
  have h₂ := ((AdE (Y y) - AdE (Y x)).le_opNorm (Z x)).trans
    (mul_le_mul_of_nonneg_right ((norm_AdE_sub_le hx hy).trans
      (mul_le_mul_of_nonneg_left hd (by norm_num))) (norm_nonneg _))
  rw [map_sub] at h₁
  have h₃ := (norm_sub_le_norm_sub_add_norm_sub _ (AdE (Y y) (Z x)) _).trans (add_le_add h₁ h₂)
  refine (mul_le_mul_of_nonneg_left h₃ (sq_nonneg _)).trans ?_
  rw [mul_add]
  refine add_le_add (by linarith only [hΔ]) ?_
  have h₄ := mul_le_mul_of_nonneg_left hZ (show 0 ≤ 16 * r * h * t by positivity)
  have h₅ := mul_le_of_le_one_right (show 0 ≤ 16 * r * h ^ 3 * t by positivity) ht.2
  linarith only [h₄, h₅]

/-- In the Hölder tests of `eq:local-divergence-size` one has `r ≤ 1`. Thus the
Lipschitz error of the adjoint action has the same Hölder bound as the form. -/
private theorem centred_holder_le {r : ℝ} (hh : h ∈ Set.Ioc (0 : ℝ) 1)
    (ht : 0 ≤ t) (hr : r ∈ Set.Icc (0 : ℝ) 1) (hβ : βd ≤ 1) :
    4 * h ^ (2 + βd) * t * r ^ βd + 16 * r * h ^ 3 * t ≤
      20 * h ^ (2 + βd) * t * r ^ βd := by
  have h₁ : h ^ 3 ≤ h ^ (2 + βd) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hh.1 hh.2 (by norm_num; linarith)
  have h₂ := mul_le_mul (Real.self_le_rpow_of_le_one hr.1 hr.2 hβ) h₁
    (pow_nonneg hh.1.le _) (Real.rpow_nonneg hr.1 _)
  linarith only [mul_le_mul_of_nonneg_right h₂ ht]

namespace IsSmoothPairRep

variable {q : PairOn N (siteBox o R)} {u : Site S.size → G.carrier}
  {A : Form1 N S.size} {F : SecondEntryForms N S.size} {β' : ℝ}
  (H : IsSmoothPairRep j βd h t β' q u A F)
  {Y : Form0 N S.size}

include H

/-- Core `lem:cell-smooth`, the bound on `p_g` in the linear gauge. No loss of
a power of the distance or of the cell side occurs in the rest. -/
theorem norm_cellGauge_p_le (hh : 0 ≤ h) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hY : ∀ x ∈ siteBox o R, ‖Y x‖ ≤ 1 / 32)
    (hδ : ∀ x ∈ siteBox o R, ∀ y ∈ siteBox o R,
      ‖Y y - Y x‖ ≤ (d1 x y : ℝ) / S.L ^ j * (2 * (h * t)))
    {b : Fin 4 × Site S.size} (hb : b ∈ innerBondsIn (siteBox o R)) :
    S.spacing j ^ 3 * ‖(F.cellGauge (S.spacing 0) Y o).p b.1 b.2‖ ≤ 82 * h ^ 3 * t := by
  obtain ⟨μ, x⟩ := b
  obtain ⟨hx, hy⟩ := mem_bondsIn.mp (innerBondsIn_subset_bondsIn _ hb)
  have ht₀ := ht.1
  have hj := S.spacing_pos j
  have hs {y : Site S.size} (hy : y ∈ siteBox o R) (hd : d1 x y ≤ 1)
      {Z : Mat} (hZ : S.spacing j ^ 2 * ‖Z‖ ≤ h ^ 2 * t) :
      S.spacing j ^ 3 * ‖adStep (S.spacing 0) Y x y Z‖ ≤ 16 * h ^ 3 * t := by
    refine norm_adStep_le (hY x hx) (hY y hy) ((hδ x hx y hy).trans ?_) hZ hh ht
    gcongr
    exact_mod_cast hd
  have hK : S.spacing j ^ 3 * ‖∑ ν, if ν ≠ μ then
      adStep (S.spacing 0) Y x (x - unit S.size ν) (F.K ν μ (x - unit S.size ν))
        else 0‖ ≤ 4 * (16 * h ^ 3 * t) := by
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans ?_
    rw [mul_sum]
    refine (sum_le_sum (g := fun _ ↦ 16 * h ^ 3 * t) fun ν _ ↦ ?_).trans_eq (by simp)
    split_ifs with hν
    · have hp := (mem_innerBondsIn.mp hb ν hν).2
      have hm := H.norm_K_add_norm_ψ_le _ _ _ hp x hx
      refine hs (plaqCorners_subset_iff.mp hp).1 ?_
        ((le_add_of_nonneg_right (by positivity)).trans hm)
      have h₁ := (BondPathIn.unit_step (P := fun _ ↦ True) (x := x - unit _ ν) ν
        trivial trivial).symm.d1_le
      simpa using h₁
    · rw [norm_zero, mul_zero]
      positivity
  have hψ := hs hy (BondPathIn.unit_step (P := fun _ ↦ True) μ trivial trivial).d1_le
    (H.norm_ψ_le _ hy)
  have hp := mul_le_mul_of_nonneg_left
    (norm_AdE_apply_le ((hY x hx).trans (by norm_num)) (F.p μ x)) (pow_nonneg hj.le 3)
  have hp' : S.spacing j ^ 3 * ‖AdE (Y x) (F.p μ x)‖ ≤ 2 * (h ^ 3 * t) := by
    refine hp.trans ?_
    rw [mul_left_comm _ (2 : ℝ)]
    exact mul_le_mul_of_nonneg_left (H.norm_p_le (μ, x) hb) (by norm_num)
  simp only [SecondEntryForms.cellGauge]
  refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
    (add_le_add (norm_add_le _ _) le_rfl)) (by positivity)).trans ?_
  rw [mul_add, mul_add]
  exact (add_le_add (add_le_add hK hψ) hp').trans_eq (by ring)

omit H in
private theorem norm_centred_le {Z : Form0 N S.size} {x : Site S.size}
    (hh : 0 ≤ h) (ht : t ∈ Set.Icc (0 : ℝ) 1) (hβ : 0 ≤ βd)
    (hx : x ∈ siteBox o R) (hY : ∀ y ∈ siteBox o R, ‖Y y‖ ≤ 1 / 32)
    (hδ : ‖Y x - Y o‖ ≤ (d1 o x : ℝ) / S.L ^ j * (2 * (h * t)))
    (hZ : S.spacing j ^ 2 * ‖Z o‖ ≤ h ^ 2 * t)
    (hΔ : S.spacing j ^ 2 * ‖Z x - Z o‖ ≤
      2 * h ^ (2 + βd) * t * ((d1 o x : ℝ) / S.L ^ j) ^ βd) :
    S.spacing j ^ 2 * ‖AdE (Y x) (Z x) - AdE (Y o) (Z o)‖ ≤
      4 * h ^ (2 + βd) * t * ((4 * R : ℝ) / S.L ^ j) ^ βd +
      16 * ((4 * R : ℝ) / S.L ^ j) * h ^ 3 * t := by
  have hd : (d1 o x : ℝ) / S.L ^ j ≤ (4 * R : ℝ) / S.L ^ j := by
    gcongr
    exact_mod_cast (d1_le_four_dinf o x).trans
      (Nat.mul_le_mul_left 4 ((dinf_comm o x).trans_le (mem_siteBox.mp hx)))
  have ht₀ := ht.1
  refine (norm_centredAd_sub_le (hY o (self_mem_siteBox _ _)) (hY x hx)
    hδ hZ hΔ hh ht (by positivity)).trans ?_
  gcongr

omit H in
private theorem norm_centred_holder {Z : Form0 N S.size} {x y : Site S.size}
    (hh : h ∈ Set.Ioc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) (hβ : βd ≤ 1)
    (hr : d1 x y ≤ S.L ^ j)
    (hx : ‖Y x‖ ≤ 1 / 32) (hy : ‖Y y‖ ≤ 1 / 32)
    (hδ : ‖Y y - Y x‖ ≤ (d1 x y : ℝ) / S.L ^ j * (2 * (h * t)))
    (hZ : S.spacing j ^ 2 * ‖Z x‖ ≤ h ^ 2 * t)
    (hΔ : S.spacing j ^ 2 * ‖Z y - Z x‖ ≤
      2 * h ^ (2 + βd) * t * ((d1 x y : ℝ) / S.L ^ j) ^ βd) :
    S.spacing j ^ 2 * ‖(AdE (Y y) (Z y) - AdE (Y o) (Z o)) -
      (AdE (Y x) (Z x) - AdE (Y o) (Z o))‖ ≤
        20 * h ^ (2 + βd) * t * ((d1 x y : ℝ) / S.L ^ j) ^ βd := by
  rw [sub_sub_sub_cancel_right]
  have hL := S.L_pos
  exact (norm_centredAd_sub_le hx hy hδ hZ hΔ hh.1.le ht (by positivity)).trans
    (centred_holder_le hh ht.1 ⟨by positivity, (div_le_one (by positivity)).mpr
      (by exact_mod_cast hr)⟩ hβ)

/-- The three separate bounds of Core `lem:cell-smooth` for the centred forms,
their Hölder numbers, and the rest. They suffice for all five local tests in
`eq:local-divergence-size`. -/
theorem isOfSizeOn_cellGauge (hr : 2 ≤ R)
    (hh : h ∈ Set.Ioc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hβ : βd ∈ Set.Icc (0 : ℝ) 1)
    (hY : ∀ x ∈ siteBox o R, ‖Y x‖ ≤ 1 / 32)
    (hδ : ∀ x ∈ siteBox o R, ∀ y ∈ siteBox o R,
      ‖Y y - Y x‖ ≤ (d1 x y : ℝ) / S.L ^ j * (2 * (h * t)))
    {γ : ℝ} (hc : 4 * h ^ (2 + βd) * t * ((4 * R : ℝ) / S.L ^ j) ^ βd +
        16 * ((4 * R : ℝ) / S.L ^ j) * h ^ 3 * t ≤ γ)
    (hd : 20 * h ^ (2 + βd) * t ≤ γ) (hp : 82 * h ^ 3 * t ≤ γ) :
    (F.cellGauge (S.spacing 0) Y o).IsOfSizeOn 1 (siteBox o R) (siteBox o R) j βd γ := by
  have hj := sq_pos_of_pos (S.spacing_pos j)
  have ho := self_mem_siteBox o R
  have hK (x : Site S.size) (μ ν : Fin 4) (hx : plaqCorners x μ ν ⊆ siteBox o R) :
      S.spacing j ^ 2 * ‖F.K μ ν x‖ ≤ h ^ 2 * t :=
    (le_add_of_nonneg_right (by positivity)).trans (H.norm_K_add_norm_ψ_le x μ ν hx o ho)
  have hbound {Z : Form0 N S.size} {x y : Site S.size} (hx : x ∈ siteBox o R)
      (hy : y ∈ siteBox o R) (hs : d1 x y ≤ S.L ^ j)
      (hZ : S.spacing j ^ 2 * ‖Z x‖ ≤ h ^ 2 * t)
      (hΔ : S.spacing j ^ 2 * ‖Z y - Z x‖ ≤
        2 * h ^ (2 + βd) * t * ((d1 x y : ℝ) / S.L ^ j) ^ βd) :
      ‖(AdE (Y y) (Z y) - AdE (Y o) (Z o)) - (AdE (Y x) (Z x) - AdE (Y o) (Z o))‖ ≤
        γ / S.spacing j ^ 2 * ((d1 x y : ℝ) / ↑(S.L ^ j : ℕ)) ^ βd := by
    rw [Nat.cast_pow, div_mul_eq_mul_div, le_div_iff₀' hj]
    exact (norm_centred_holder (o := o) hh ht hβ.2 hs (hY x hx) (hY y hy) (hδ x hx y hy)
      hZ hΔ).trans (mul_le_mul_of_nonneg_right hd (by positivity))
  constructor
  · intro x hx μ ν hq
    have h₀ := plaqCorners_subset_siteBox_self hr o μ ν
    exact (norm_centred_le (Z := F.K μ ν) hh.1.le ht hβ.1 hx hY (hδ o ho x hx)
      (hK o μ ν h₀) ((le_add_of_nonneg_right (by positivity)).trans
        (H.norm_K_sub_add_norm_ψ_sub_le o x μ ν h₀ hq))).trans hc
  · intro i x y path hx hy _ _ hs hQ
    have hx' : plaqCorners x i.1 i.2 ⊆ siteBox o R :=
      plaqCorners_subset_of_forall_plaqCell fun z hz ↦ hQ z (subset_boxHull _ (Or.inl hz))
    have hy' : plaqCorners y i.1 i.2 ⊆ siteBox o R := by
      refine plaqCorners_subset_of_forall_plaqCell fun z hz ↦ ?_
      have := hQ _ (subset_boxHull _ (Or.inr (Set.vadd_mem_vadd_set hz)))
      rwa [vadd_eq_add, ← ofs_ofs, ofs_displacement] at this
    simpa [Ad, SecondEntryForms.cellGauge] using hbound (Z := F.K i.1 i.2) hx hy hs (hK _ _ _ hx')
      ((le_add_of_nonneg_right (by positivity)).trans
        (H.norm_K_sub_add_norm_ψ_sub_le x y i.1 i.2 hx' hy'))
  · intro x hx _
    exact (norm_centred_le (Z := F.ψ) hh.1.le ht hβ.1 hx hY (hδ o ho x hx)
      (H.norm_ψ_le o ho) (H.norm_ψ_sub_le o ho x hx)).trans hc
  · intro _ x y path hx hy _ _ hs _
    simpa [Ad, SecondEntryForms.cellGauge] using hbound (Z := F.ψ) hx hy hs (H.norm_ψ_le x hx)
      (H.norm_ψ_sub_le x hx y hy)
  · exact fun _ hb _ ↦ (H.norm_cellGauge_p_le hh.1.le ht hY hδ hb).trans hp

/-- The centred second entry of Core `lem:cell-smooth`, also for the coefficients
used in holomorphic continuation. On the box of a near domain the factor in
parentheses is at most `1 + 8 (d+2) M`, by `cellGauge_radius`. -/
theorem cellGauge_second (hG : G.LieInput) (hr : 2 ≤ R) (hR : 2 * (4 * R + 1) < S.size)
    (hh : h ∈ Set.Ioc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hβ : βd ∈ Set.Icc (0 : ℝ) 1) (hb : β' ≤ βd)
    (hs : (4 * R : ℝ) / S.L ^ j * (h * t) ≤ 1 / 512)
    (hm : ∀ i, C i ∈ G.lieC) (hc : ∀ i, S.spacing j * ‖C i‖ ≤ 2 * (h * t)) :
    (F.cellGauge (S.spacing 0) (linExp (S.spacing 0) C (crdAt o)) o).IsFormOf G
      (S.spacing 0) 1 (siteBox o R)
      (((q.gauge fun x ↦ u x).gauge (linGauge (S.spacing 0) C (crdAt o))).J) ∧
    (F.cellGauge (S.spacing 0) (linExp (S.spacing 0) C (crdAt o)) o).IsOfSizeOn 1
      (siteBox o R) (siteBox o R) j βd
      (82 * (1 + (4 * R : ℝ) / S.L ^ j) * h ^ (2 + β') * t) := by
  have ht₀ := ht.1
  have hh₀ := hh.1
  have hY (x : Site S.size) (hx : x ∈ siteBox o R) :
      ‖linExp (S.spacing 0) C (crdAt o) x‖ ≤ 1 / 32 := by
    have hd := (d1_le_four_dinf o x).trans
      (Nat.mul_le_mul_left 4 ((dinf_comm o x).trans_le (mem_siteBox.mp hx)))
    refine (norm_linExp_crdAt_le_of_spacing hc o x).trans (le_trans
      (b := (4 * R : ℝ) / S.L ^ j * (2 * (h * t))) ?_ (by linarith only [hs]))
    gcongr
    exact_mod_cast hd
  constructor
  · exact H.isFormOf.cellGauge (Y := linExp (S.spacing 0) C (crdAt o)) hG
      (fun x _ ↦ (G.lieCSubmodule hG).sum_mem fun i _ ↦
        (G.lieCSubmodule hG).smul_mem _ (hm i)) (plaqCorners_subset_siteBox_self hr o)
  have h₂ : h ^ (2 + βd) ≤ h ^ (2 + β') :=
    Real.rpow_le_rpow_of_exponent_ge hh.1 hh.2 (by linarith)
  have h₃ : h ^ 3 ≤ h ^ (2 + β') := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hh.1 hh.2 (by norm_num; linarith [hβ.2])
  set r := (4 * R : ℝ) / S.L ^ j
  have hr₀ : 0 ≤ r := by unfold r; positivity
  have hr₁ : 1 ≤ 1 + r := by linarith
  have hrβ : r ^ βd ≤ 1 + r := by
    refine (Real.rpow_le_rpow hr₀ (by linarith : r ≤ 1 + r) hβ.1).trans ?_
    simpa using Real.rpow_le_rpow_of_exponent_le hr₁ hβ.2
  refine H.isOfSizeOn_cellGauge hr hh ht hβ hY (fun x hx y hy ↦ ?_) ?_ ?_ ?_
  · rw [linExp_sub_crdAt hR hx hy]
    exact norm_linExp_crdAt_le_of_spacing hc x y
  · calc
      _ ≤ 4 * h ^ (2 + β') * t * (1 + r) + 16 * (1 + r) * h ^ (2 + β') * t := by
        gcongr
        linarith
      _ = 20 * (1 + r) * h ^ (2 + β') * t := by ring
      _ ≤ _ := by gcongr; norm_num
  · have h₂₀ : (20 : ℝ) ≤ 82 * (1 + r) := by linarith
    gcongr
  · have h₈₂ : (82 : ℝ) ≤ 82 * (1 + r) := by linarith
    gcongr

end IsSmoothPairRep

end CoreLean.WilsonLoop
