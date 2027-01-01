module

public import CoreLean.WilsonLoop.Core.GradientAverage
public import CoreLean.WilsonLoop.Core.MovedFamilyConstants
public import CoreLean.WilsonLoop.Core.RegularAverageSource
import CoreLean.WilsonLoop.Core.GradientMeanAverage
import CoreLean.WilsonLoop.Core.RegularAverageFieldHolder
public import CoreLean.WilsonLoop.Core.TwoRunFields

/-!
# The averages of a regular gauge field: the linear part of the first average

The linear part `Q₁ = Q(U)` of the first average keeps the supremum of a `1`-form up to `C`,
and its gradient and Hölder numbers with the transports of `M(U)` up to
`C α_r (a₀/a_j)` and `C α_r (a₀/a_j)^{1-β}` times the lower numbers.

## Main definitions

* `RegularAverageFieldSupBounds`, `RegularAverageFieldHolderBounds`: the first two bounds and the
  third bound of Supplement `lem:regular-averages`(ii) with the numbers `C, c`.

## Main statements

* `IsLocalShift.firstQ_apply_cast`: the first average at a site of run A is the linear part of the
  average at the centre of its block.
* `IsRegularAverageSetting.plaqBoundHS_of_subset`: the plaquettes of `U` on a part of `X⁺` are at
  most `α_r (a_{-1}/a_j)²`.
* `IsLocalShift.norm_gradU_firstQ_le`: a forward difference of `Q(U)Z` at the spacing `1` of run B
  as a component of the gradient at the spacing `a₀` of run A.
* `exists_regularAverageFieldSupBounds`: the supremum and the gradient.
* `exists_regularAverageFieldHolderBounds`: the Hölder number.
* `exists_regularAverageFieldBounds`: numbers `C ≥ 1`, `c ∈ (0, 1]` with
  `RegularAverageFieldBounds`.

## Implementation notes

The supremum and the gradient are bounded bond by bond on the cube of
half-width `6a₀` around the centre `Ly` of the block of a site `y` of `X`, which lies in `X⁺`
(`IsLocalShift.boxR_subset_fineSet_plusDomain`). The plaquettes of `U` there are at most
`ω = α_r (a_{-1}/a_j)²`, and the error `C ω M` of the gradient at the spacing `1` of run B is
`C α_r (a_{-1}/a_j)² a₀⁻¹ M ≤ C α_r (a₀/a_j) a_j⁻¹ M` at the spacing `a₀` of run A.

## References

Supplement `lem:regular-averages`(ii), `def:regular-families`. Core `prop:relative-average`,
`lem:moved-transports`, `lem:axial-box`.
-/

@[expose] public section

noncomputable section

open Set
open scoped Matrix.Norms.L2Operator

namespace CoreLean

open Lattices SeqDom SequenceAverages SequenceOperators MultiscaleAverages RetainedSmallField
  RetainedVariational PairConcrete LatticePaths WilsonLoop RelativeAverage BlockHolonomies

variable {N : ℕ} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

namespace Lattices.SeqDom.IsLocalShift

variable {A : SeqDom} (s : A.IsLocalShift)

/-- **The first average at a site of run A** is the linear part `Q(U)` at the bond of the centre of
its block (Supplement `def:two-local-sequences`(iv)). -/
theorem firstQ_apply_cast (U : Config N (SequenceAverages.N0 s.fine))
    (Z : Form1 N (SequenceAverages.N0 s.fine)) (κ : Fin 4)
    (y : Site (nn (hS A) A.mT (A.k + 1) 1)) :
    firstQ U Z κ (y.cast (nn_succ_succ (hS A) A.mT A.k 0)) =
      Qstep (hS A) A.mT (A.k + 1) 0 U Z κ y := by
  rw [firstQ_apply, Form1.castₗ_apply]
  exact Form1.cast_apply_cast _ _ _ _

/-- **The gradient of the first average in the units of run A** (Supplement
`lem:regular-averages`(ii)): if the forward difference of `Q(U)Z` with the transports of `M(U)`, at
the spacing `1`, is at most `L a_{-1} K + E`, then the component of the gradient at the spacing
`a₀ = L a_{-1}` is at most `K + E/a₀`. -/
theorem norm_gradU_firstQ_le {U : Config N (SequenceAverages.N0 s.fine)}
    {Z : Form1 N (SequenceAverages.N0 s.fine)} {μ ν : Fin 4}
    {y : Site (nn (hS A) A.mT (A.k + 1) 1)} {K E : ℝ}
    (hb : ‖Dfw 1 (Mcfg (hS A) A.mT (A.k + 1) (fun _ ↦ True) (fun W ↦ LogM (W : Mat)) 0 U) μ
      (Qstep (hS A) A.mT (A.k + 1) 0 U Z ν) y‖ ≤ (2 * hS A + 1 : ℕ) * (a0 s.fine * K) + E) :
    ‖Transports.gradU (aC A) (s.twoRunAverage U) (firstQ U Z) (μ, ν)
      (y.cast (nn_succ_succ (hS A) A.mT A.k 0))‖ ≤ K + E / a0 A := by
  have ha := a0_pos (S := A)
  rw [WalkLocal.Dfw_one_eq (aC_ne_zero (S := A)) _ μ _ y, WilsonLoop.norm_aC_smul, ← mul_assoc,
    ← L_eq A, s.L_mul_a0_fine] at hb
  have hM : s.twoRunAverage U = (Mcfg (hS A) A.mT (A.k + 1) (fun _ ↦ True)
      (fun W ↦ LogM (W : Mat)) 0 U).cast (nn_succ_succ (hS A) A.mT A.k 0) := rfl
  have hQ : firstQ U Z = Form1.cast (nn_succ_succ (hS A) A.mT A.k 0)
      (Qstep (hS A) A.mT (A.k + 1) 0 U Z) := rfl
  rw [hM, hQ, Transports.gradU, Dfw_cast]
  calc _ ≤ (a0 A * K + E) / a0 A := (le_div_iff₀' ha).2 hb
    _ = K + E / a0 A := by field_simp

end Lattices.SeqDom.IsLocalShift

namespace WilsonLoop

/-- **Supplement `lem:regular-averages`(ii), the first two bounds**, with the numbers `C, c`: the
supremum and the gradient of `Q₁Z = Q(U)Z`. -/
def RegularAverageFieldSupBounds [NeZero N] (G : GaugeGroup N) (L : ℕ) (C c : ℝ) : Prop :=
  ∀ {A : SeqDom} (s : A.IsLocalShift), A.L = L →
  ∀ {j : ℕ} {X : Set (Tor (ellT A.L A.mT))} {U : Config N (SequenceAverages.N0 s.fine)} {αr : ℝ},
    IsRegularAverageSetting G s j X U αr → αr ≤ c →
  ∀ (Z : Form1 N (SequenceAverages.N0 s.fine)),
    sup1On A X (firstQ U Z) ≤ C * sup1On s.fine (plusDomain A X) Z ∧
    sp A.L A.k j ^ 2 * supGradOn A X (s.twoRunAverage U) (firstQ U Z) ≤
      sp A.L A.k j ^ 2 * supGradOn s.fine (plusDomain A X) U Z +
        C * αr * (a0 A / sp A.L A.k j) * (sp A.L A.k j * sup1On s.fine (plusDomain A X) Z)

namespace IsRegularAverageSetting

variable {A : SeqDom} {s : A.IsLocalShift} {j : ℕ} {X : Set (Tor (ellT A.L A.mT))}
  {U : Config N (SequenceAverages.N0 s.fine)} {αr : ℝ}

/-- The plaquettes of `U` on a part of `X⁺` are at most `α_r (a_{-1}/a_j)²` in `|·|`, those with
`μ = ν` included: `IsRegularAverageSetting.plaqBoundHS` in the spacings of run B
(Supplement `eq:regular-conditions`). -/
theorem plaqBoundHS_of_subset (hset : IsRegularAverageSetting G s j X U αr) {R : Set (Site _)}
    (hR : R ⊆ fineSet s.fine (plusDomain A X)) :
    PlaqBoundHS U R (αr * (a0 s.fine / sp s.fine.L s.fine.k (j + 1)) ^ 2) := by
  apply hset.plaqBoundHS.mono hR
  rw [← s.curvature_eq, ← A.sp_shift j]

/-- The plaquette bound `α_r (a_{-1}/a_j)²` of Supplement `eq:regular-conditions` is at most
`α_r`. -/
theorem mul_sq_le (hset : IsRegularAverageSetting G s j X U αr) :
    αr * (a0 s.fine / sp s.fine.L s.fine.k (j + 1)) ^ 2 ≤ αr := by
  have ha := a0_pos (S := s.fine)
  have hle := s.a0_fine_le_sp j
  rw [← A.sp_shift j] at hle
  refine mul_le_of_le_one_right hset.nonneg (pow_le_one₀ (div_nonneg ha.le (ha.le.trans hle)) ?_)
  exact div_le_one_of_le₀ hle (ha.le.trans hle)

end IsRegularAverageSetting

/-- The covariant forward differences at the spacing `1` in `X` are at most `a₀ ‖∇_U Z‖_X`
(Supplement `lem:regular-averages`(ii)). -/
theorem norm_Dfw_one_le_mul_supGradOn {S : SeqDom} {X : Set (Tor (ellT S.L S.mT))}
    (U : Config N (SequenceAverages.N0 S)) (Z : Form1 N (SequenceAverages.N0 S)) {μ ν : Fin 4}
    {z : Site (SequenceAverages.N0 S)} (hz : PlaqIn (fineSet S X) μ ν z) :
    ‖Dfw 1 U μ (Z ν) z‖ ≤ a0 S * supGradOn S X U Z := by
  rw [WalkLocal.Dfw_one_eq (aC_ne_zero (S := S)) U μ (Z ν) z, norm_aC_smul]
  exact mul_le_mul_of_nonneg_left (le_supOn (f := fun q : Fin 4 × Fin 4 × Site _ ↦
    ‖Transports.gradU (aC S) U Z (q.1, q.2.1) q.2.2‖) (a := (μ, ν, z)) hz) (a0_pos (S := S)).le

/-- **The error of the gradient in the units of run A** (Supplement `lem:regular-averages`(ii)):
`C α_r (b/t)² M/a ≤ C' α_r (a/t) (t M)/t²` for `b ≤ a` and `C ≤ C'`, used for `b = a_{-1}`,
`a = a₀`, `t = a_j`. -/
private theorem gradient_error_le {C C' αr a b t M : ℝ} (hC : 0 ≤ C) (hCC' : C ≤ C') (hα : 0 ≤ αr)
    (hb : 0 ≤ b) (hba : b ≤ a) (ha : 0 < a) (ht : 0 < t) (hM : 0 ≤ M) :
    C * (αr * (b / t) ^ 2) * M / a ≤ C' * αr * (a / t) * (t * M) / t ^ 2 := by
  have hab : b ^ 2 / a ≤ a := by
    rw [div_le_iff₀ ha]
    nlinarith
  have hC' : 0 ≤ C' := hC.trans hCC'
  calc C * (αr * (b / t) ^ 2) * M / a = C * αr * (b ^ 2 / a) * M / t ^ 2 := by field_simp
    _ ≤ C' * αr * a * M / t ^ 2 := by gcongr
    _ = C' * αr * (a / t) * (t * M) / t ^ 2 := by field_simp

/-- **Supplement `lem:regular-averages`(ii), the first two bounds**: the numbers `C ≥ 1`,
`c ∈ (0, 1]` exist, depending on `L` and `G` only. -/
theorem exists_regularAverageFieldSupBounds [NeZero N] [CompactSpace G.carrier] (L : ℕ) :
    ∃ C c : ℝ, 1 ≤ C ∧ c ∈ Ioc (0 : ℝ) 1 ∧ RegularAverageFieldSupBounds G L C c := by
  obtain ⟨c₁, C₁, hc₁, hC₁, hsup⟩ :=
    exists_norm_Qstep_le_of_plaqBoundHS G G.isClosed_mats ((L - 1) / 2)
  obtain ⟨c₂, C₂, hc₂, hC₂, hgrad⟩ :=
    exists_norm_Dfw_Qstep_le_of_plaqBoundHS G G.isClosed_mats ((L - 1) / 2)
  refine ⟨1 + C₁ + C₂, min (min c₁ c₂) 1, by linarith,
    ⟨lt_min (lt_min hc₁ hc₂) one_pos, min_le_right _ _⟩, ?_⟩
  intro A s hA j X U αr hset hαr Z
  subst hA
  set e := nn_succ_succ (hS A) A.mT A.k 0
  set M := sup1On s.fine (plusDomain A X) Z
  set K := supGradOn s.fine (plusDomain A X) U Z
  set ω := αr * (a0 s.fine / sp s.fine.L s.fine.k (j + 1)) ^ 2
  have hM : 0 ≤ M := supOn_nonneg fun _ ↦ norm_nonneg _
  have hK : 0 ≤ K := supOn_nonneg fun _ ↦ norm_nonneg _
  have hαr₀ := hset.nonneg
  have hω : 0 ≤ ω := mul_nonneg hαr₀ (sq_nonneg _)
  have hωαr : ω ≤ αr := hset.mul_sq_le
  have hαr₁ : αr ≤ 1 := hαr.trans (min_le_right _ _)
  have hj : 0 < A.k + 1 := A.k.succ_pos
  have hA₂ : 2 ≤ A.mT + A.k := by
    have := A.one_le_mT
    have := hset.one_le
    have := hset.le_k
    omega
  have hn := s.two_mul_add_two_le_N0 hA₂
  -- the cube of half-width `6L` around the centre of the block of a site of `X` lies in `X⁺`
  have hcube {y : Site (nn (hS A) A.mT (A.k + 1) 1)} (hy : A.ef (y.cast e) ∈ X) :=
    s.boxR_subset_fineSet_plusDomain (X := X) (z := up (hS A) A.mT (A.k + 1) 0 y)
      (by rwa [s.ef_up])
  have hbonds {y : Site (nn (hS A) A.mT (A.k + 1) 1)} (hy : A.ef (y.cast e) ∈ X) (ρ z)
      (hz : z ∈ boxR (up (hS A) A.mT (A.k + 1) 0 y) (fun _ ↦ -(6 * ((2 * hS A + 1 : ℕ) : ℤ)))
        (fun _ ↦ 6 * ((2 * hS A + 1 : ℕ) : ℤ)))
      (hz' : z + unit (nn (hS A) A.mT (A.k + 1) 0) ρ ∈ boxR (up (hS A) A.mT (A.k + 1) 0 y)
        (fun _ ↦ -(6 * ((2 * hS A + 1 : ℕ) : ℤ))) (fun _ ↦ 6 * ((2 * hS A + 1 : ℕ) : ℤ))) :
      U ρ z ∈ G.carrier ∧ ‖Z ρ z‖ ≤ M :=
    ⟨hset.mem_carrier ρ z ⟨hcube hy hz, hcube hy hz'⟩,
      norm_le_sup1On s.fine Z ⟨hcube hy hz, hcube hy hz'⟩⟩
  have hωc₁ : ω ≤ c₁ := hωαr.trans (hαr.trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hωc₂ : ω ≤ c₂ := hωαr.trans (hαr.trans ((min_le_left _ _).trans (min_le_right _ _)))
  refine ⟨?_, ?_⟩
  · -- the supremum: `‖Q(U)Z‖ ≤ M + C₁ ω M ≤ C M`
    refine (supOn_le_iff (by positivity)).2 ?_
    rintro ⟨κ, y'⟩ hy'
    obtain ⟨y, rfl⟩ := Site.cast_surjective e y'
    have hy : A.ef (y.cast e) ∈ X := hy'.1
    have hb := hsup hj hn (hbonds hy) hω hωc₁ hM (hset.plaqBoundHS_of_subset (hcube hy)) κ
    change ‖firstQ U Z κ (y.cast e)‖ ≤ _
    rw [s.firstQ_apply_cast]
    refine hb.trans ?_
    nlinarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hωαr.trans hαr₁) hC₁) hM]
  · -- the gradient: `‖∇Q(U)Z‖ ≤ ‖∇Z‖ + C₂ ω M / a₀`
    set t := sp A.L A.k j
    have ht : 0 < t := Lattices.sp_pos A.Lpos j
    have ha := a0_pos (S := A)
    have hsite : ∀ μ ν (y' : Site (SequenceAverages.N0 A)), PlaqIn (fineSet A X) μ ν y' →
        ‖Transports.gradU (aC A) (s.twoRunAverage U) (firstQ U Z) (μ, ν) y'‖ ≤
          K + C₂ * ω * M / a0 A := by
      intro μ ν y' hy'
      obtain ⟨y, rfl⟩ := Site.cast_surjective e y'
      have hy : A.ef (y.cast e) ∈ X := hy'.1
      exact s.norm_gradU_firstQ_le (hgrad hj hn (hbonds hy) hω hωc₂ hM
        (hset.plaqBoundHS_of_subset (hcube hy)) (Mcfg_LogM ..) fun z hz ↦
          norm_Dfw_one_le_mul_supGradOn U Z
            ⟨hcube hy hz.1, hcube hy hz.2.1, hcube hy hz.2.2.1, hcube hy hz.2.2.2⟩)
    have herr : C₂ * ω * M / a0 A ≤ (1 + C₁ + C₂) * αr * (a0 A / t) * (t * M) / t ^ 2 := by
      have hω' : ω = αr * (a0 s.fine / t) ^ 2 := by simp only [ω, t, ← A.sp_shift j]
      rw [hω']
      exact gradient_error_le hC₂ (by linarith) hαr₀ (a0_pos (S := s.fine)).le
        s.a0_fine_le_a0 ha ht hM
    calc t ^ 2 * supGradOn A X (s.twoRunAverage U) (firstQ U Z) ≤
          t ^ 2 * (K + (1 + C₁ + C₂) * αr * (a0 A / t) * (t * M) / t ^ 2) := by
          gcongr
          refine (supOn_le_iff (by positivity)).2 fun ⟨μ, ν, y'⟩ hy' ↦ ?_
          exact (hsite μ ν y' hy').trans (add_le_add le_rfl herr)
      _ = t ^ 2 * K + (1 + C₁ + C₂) * αr * (a0 A / t) * (t * M) := by field_simp

/-- **Supplement `lem:regular-averages`(ii), the third bound**, with the numbers `C, c`: the Hölder
number of the gradient of `Q₁Z = Q(U)Z`. -/
def RegularAverageFieldHolderBounds [NeZero N] (G : GaugeGroup N) (L : ℕ) (C c : ℝ) : Prop :=
  ∀ {A : SeqDom} (s : A.IsLocalShift), A.L = L →
  ∀ {j : ℕ} {X : Set (Tor (ellT A.L A.mT))} {U : Config N (SequenceAverages.N0 s.fine)} {αr : ℝ},
    IsRegularAverageSetting G s j X U αr → αr ≤ c →
  ∀ {β : ℝ}, β ∈ Ioo (0 : ℝ) 1 → ∀ (Z : Form1 N (SequenceAverages.N0 s.fine)),
    sp A.L A.k j ^ 2 * holderGradOn A X j (s.twoRunAverage U) β (firstQ U Z) ≤
      sp A.L A.k j ^ 2 * holderGradOn s.fine (plusDomain A X) (j + 1) U β Z +
        C * αr * (a0 A / sp A.L A.k j) ^ (1 - β) *
          (sp A.L A.k j * sup1On s.fine (plusDomain A X) Z +
            sp A.L A.k j ^ 2 * supGradOn s.fine (plusDomain A X) U Z)

/-- **Supplement `lem:regular-averages`(ii), the third bound**: the numbers `C ≥ 1`,
`c ∈ (0, 1]` exist, depending on `L` and `G` only. -/
theorem exists_regularAverageFieldHolderBounds [NeZero N] [CompactSpace G.carrier]
    [ConnectedSpace G.carrier] (L : ℕ) :
    ∃ C c : ℝ, 1 ≤ C ∧ c ∈ Ioc (0 : ℝ) 1 ∧ RegularAverageFieldHolderBounds G L C c := by
  obtain ⟨C, c, -, hc, hbound⟩ :=
    IsRegularAverageSetting.exists_holderGradOn_firstQ_le (G := G) L
  refine ⟨max 1 C, min c 1, le_max_left _ _, ⟨lt_min hc one_pos, min_le_right _ _⟩, ?_⟩
  intro A s hA j X U αr hset hαr β hβ Z
  refine (hbound s hA hset (hαr.trans (min_le_left _ _)) hβ Z).trans ?_
  have hsp := (Lattices.sp_pos (k := A.k) A.Lpos j).le
  have ha : 0 ≤ a0 A / sp A.L A.k j := div_nonneg (a0_pos (S := A)).le hsp
  have h1 : 0 ≤ sup1On s.fine (plusDomain A X) Z := supOn_nonneg fun _ ↦ norm_nonneg _
  have h2 : 0 ≤ supGradOn s.fine (plusDomain A X) U Z := supOn_nonneg fun _ ↦ norm_nonneg _
  have hαr₀ := hset.nonneg
  gcongr
  exact le_max_right _ _

/-- **Supplement `lem:regular-averages`(ii)**: the numbers `C ≥ 1`, `c ∈ (0, 1]` exist, depending
on `L` and `G` only. -/
theorem exists_regularAverageFieldBounds [NeZero N] [CompactSpace G.carrier]
    [ConnectedSpace G.carrier] (L : ℕ) :
    ∃ C c : ℝ, 1 ≤ C ∧ c ∈ Ioc (0 : ℝ) 1 ∧ RegularAverageFieldBounds G L C c := by
  obtain ⟨C₁, c₁, hC₁, ⟨hc₁, hc₁'⟩, h₁⟩ := exists_regularAverageFieldSupBounds (G := G) L
  obtain ⟨C₂, c₂, hC₂, ⟨hc₂, hc₂'⟩, h₂⟩ := exists_regularAverageFieldHolderBounds (G := G) L
  refine ⟨max C₁ C₂, min c₁ c₂, hC₁.trans (le_max_left _ _), ⟨lt_min hc₁ hc₂,
    (min_le_left _ _).trans hc₁'⟩, ?_⟩
  intro A s hA j X U αr hset hαr β hβ Z
  obtain ⟨hsup, hgrad⟩ := h₁ s hA hset (hαr.trans (min_le_left _ _)) Z
  have hhol := h₂ s hA hset (hαr.trans (min_le_right _ _)) hβ Z
  have hsp := (Lattices.sp_pos (k := A.k) A.Lpos j).le
  have ha : 0 ≤ a0 A / sp A.L A.k j := div_nonneg (a0_pos (S := A)).le hsp
  have h1 : 0 ≤ sup1On s.fine (plusDomain A X) Z := supOn_nonneg fun _ ↦ norm_nonneg _
  have h2 : 0 ≤ supGradOn s.fine (plusDomain A X) U Z := supOn_nonneg fun _ ↦ norm_nonneg _
  have hαr₀ := hset.nonneg
  refine ⟨hsup.trans ?_, hgrad.trans ?_, hhol.trans ?_⟩
  · gcongr
    exact le_max_left _ _
  · gcongr
    exact le_max_left _ _
  · gcongr
    exact le_max_right _ _

end WilsonLoop

end CoreLean
