module

public import CoreLean.OldTermsAdd
public import CoreLean.WilsonLoop.Core.CellIdentitySecond
public import CoreLean.WilsonLoop.Core.SmallDomainAgreement
public import CoreLean.WilsonLoop.Core.TorusAgreement
public import CoreLean.WilsonLoop.ForMathlib.Topology.Algebra.InfiniteSum.StableSum
public import CoreLean.WilsonLoop.Proof.AffineCellCover
public import CoreLean.WilsonLoop.Proof.AffineCellLifts
public import CoreLean.WilsonLoop.Proof.CellEnergyAllBlockSizes
public import CoreLean.WilsonLoop.Proof.FrameSmallRegular

/-!
# The cell identity in infinite volume

Supplement `lem:cell-identity`(iii), for the families which are regular near the trivial pair, and
for the regular terms of the first kind. On each torus the sum of the affine Hessians over the
domains near a cell is the Hessian of the action, multiplied by the coefficient of the family, up to
the energy of Core `lem:cell-energy`. Along the covers the energy tends to zero. The terms of the
domains in a box about the cell do not change, and the domains which leave the box have an
exponentially small sum.

## Main statements

* `CubeGrid.lt_linSize_of_not_subset`: a connected set of cubes through a cell which leaves the box
  of radius `r + 1` about it has linear size greater than `r`.
* `RegularFamily.sum_norm_affineCellTerm_le`: the tail of the cell terms over integer lifts.
* `RegularFamily.isBilinearMap_affineCellTerm`,
  `RegularFamily.IsNearRegular.affineCellTerm_comm`.
* `mem_span_realCurvatures`: the curvatures with values in `𝔤ᶜ` are combinations of real ones.
* `tendsto_cellEnergy_onTorus`: the energy of a cell tends to zero along the covers.
* `hasSum_of_tendsto_sum_cellLifts`: the sum over the infinite lattice as a limit along the covers.
* `cellIdentity_infiniteVolume_of_isSmallRegular_of_agreeOnClasses`: the cell identity for families
  of either kind which agree on classes of pairs;
  `cellIdentity_infiniteVolume_of_isSmallRegular`: on the spaces `𝔘^c_j(X; α₀, α₁)`;
  `cellIdentity_infiniteVolume`: for the regular terms.

## References

* Supplement `lem:cell-identity`; Core `lem:cell-energy`, `def:reference-coefficient`,
  `eq:small-domain-agreement`; [WL] `eq:beta-definition`, `lem:infinite-volume`.
-/

@[expose] public section

open Finset Filter
open scoped ComplexStarModule Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedSmallField Lattices Blocks

local notation "idx" n:arg x:arg => (fun μ ↦ ((x μ : ℤ) : ZMod n))
local notation "box" b:arg r:arg =>
  Fintype.piFinset (fun μ ↦ Finset.Icc (b μ - (r : ℕ)) (b μ + (r : ℕ)))

/-! ### Boxes of cubes -/

namespace CubeGrid

variable {n : ℕ} [NeZero n] {π : CubeGrid n} {b : Fin 4 → ℤ} {R r : ℕ}
  {X : Finset (Fin 4 → ℤ)}

/-- **A connected set of cubes through `b` which leaves the box of radius `r + 1` about `b` has
linear size greater than `r`** (Supplement, the proof of `lem:cell-identity`(iii)). The set is the
image of integer indices in a box of side less than the period. -/
theorem lt_linSize_of_not_subset (hR : 2 * R < π.num) (hX : X ⊆ box b R)
    (hr : ¬X ⊆ box b (r + 1)) (hconn : Cubes.IsConn (X.image fun x ↦ idx π.num x))
    (hb : idx π.num b ∈ X.image fun x ↦ idx π.num x) :
    (r : ℝ) < π.linSize (X.image fun x ↦ idx π.num x) := by
  by_contra! h
  refine hr fun x hx ↦ ?_
  have hxR := hX hx
  rcases le_total R (r + 1) with hle | hle
  · exact piFinset_Icc_subset_of_le b hle hxR
  have hd := dinf_le_iff.2
    (Cubes.near_iff.1 (near_of_linSize_le hconn h (mem_image_of_mem _ hx) hb))
  obtain ⟨y, hy, hxy⟩ := exists_intCast_eq_of_dinf_le hd
  exact injOn_intCast_piFinset_Icc hR (piFinset_Icc_subset_of_le b hle hy) hxR hxy ▸ hy

/-- The sets in a box of radius `r` about `b`, with `4 (r + 1)` at most the number of cubes, lie in
the cube of half the side of the torus about `b`. -/
theorem powerset_subset_cellLifts (hr : 4 * (r + 1) ≤ π.num) (hrR : r ≤ R) :
    (box b r).powerset ⊆ π.cellLifts b R (siteBox (π.centre (idx π.num b)) (n / 4)) := by
  intro X hX
  rw [mem_powerset] at hX
  refine mem_cellLifts.2 ⟨hX.trans (piFinset_Icc_subset_of_le b hrR), fun x hx ↦
    mem_siteBox.2 ?_⟩
  obtain ⟨y, hy, hxy⟩ := mem_image.1 (mem_unionSites.1 hx)
  have hd (μ) : cd (π.cubeOf x μ - (b μ : ZMod π.num)) ≤ r := by
    have := mem_Icc.1 (Fintype.mem_piFinset.1 (hX hy) μ)
    rw [← hxy, ← Int.cast_sub]
    exact (cd_intCast_le _).trans (by omega)
  refine (dinf_centre_le hd).trans ((Nat.le_div_iff_mul_le four_pos).2 ?_)
  calc ((π.side - 1) / 2 + π.side * r) * 4 ≤ π.side * (4 * (r + 1)) := by
        have h : (π.side - 1) / 2 ≤ π.side := (Nat.div_le_self _ 2).trans (Nat.sub_le _ _)
        linarith only [h]
    _ ≤ n := (Nat.mul_le_mul_left _ hr).trans_eq π.side_mul_num

end CubeGrid

/-! ### The cell term as a bilinear form -/

namespace RegularFamily

variable {N : ℕ} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

section

variable {n : ℕ} [NeZero n] {π c : CubeGrid n} (E : RegularFamily N π c) (hG : G.LieInput) (a : ℝ)

/-- The mixed affine Hessian is complex bilinear in the two curvatures. -/
theorem isBilinearMap_mixedAffineForm (o : Site n) (X : Finset π.Idx) (z : c.Idx) :
    IsBilinearMap ℂ fun F F' : Fin 4 → Fin 4 → Mat ↦ E.mixedAffineForm hG a o F F' X z := by
  let ℓ : (Fin 4 → Fin 4 → Mat) →ₗ[ℂ] NearForms n hG :=
    (toNearForms hG).toLinearMap ∘ₗ LinearMap.inl ℂ _ _ ∘ₗ constCurvatureForm a o
  let D := fderiv ℂ (fderiv ℂ fun v : NearForms n hG ↦ E X (nearChart hG a (π.unionSites X) v) z) 0
  change IsBilinearMap ℂ fun F F' ↦ D (ℓ F) (ℓ F')
  constructor <;> intros <;> simp only [map_add, map_smul, _root_.add_apply, _root_.smul_apply]

/-- The contribution of a domain to a cell is complex bilinear in the two curvatures
(Supplement, the proof of `lem:cell-identity`(iii)). -/
theorem isBilinearMap_affineCellTerm (b o : Fin 4 → ℤ) (X : Finset (Fin 4 → ℤ)) :
    IsBilinearMap ℂ fun F F' : Fin 4 → Fin 4 → Mat ↦ E.affineCellTerm hG a b o F F' X := by
  have h := E.isBilinearMap_mixedAffineForm hG a (idx n o) (X.image fun x ↦ idx π.num x)
  unfold affineCellTerm
  dsimp only
  split_ifs
  · constructor <;> intros <;>
      simp only [(h _).add_left, (h _).add_right, (h _).smul_left, (h _).smul_right,
        sum_add_distrib, smul_sum]
  · constructor <;> intros <;> simp

variable {E hG a}

/-- **The tail of the cell terms.** A bound on the mixed Hessians of the torus domains through the
cell of linear size at least `D` in the cube `Q` bounds the sum of the cell terms over integer
lifts whose images have this size (Supplement `lem:cell-identity`(i)). -/
theorem sum_norm_affineCellTerm_le {b o : Fin 4 → ℤ} {F F' : Fin 4 → Fin 4 → Mat} {R : ℕ}
    {Q : Finset (Site n)} {D K : ℝ} (hR : 2 * R < π.num)
    (h : ∀ s : Finset (Finset π.Idx),
      (∀ Y ∈ s, Cubes.IsConn Y ∧ idx π.num b ∈ Y ∧ D ≤ π.linSize Y ∧ π.unionSites Y ⊆ Q) →
      ∑ z ∈ c.pointsIn (π.sites (idx π.num b)), ∑ Y ∈ s,
        ‖E.mixedAffineForm hG a (idx n o) F F' Y z‖ ≤ K)
    {s : Finset (Finset (Fin 4 → ℤ))} (hs : s ⊆ π.cellLifts b R Q)
    (hD : ∀ X ∈ s, Cubes.IsConn (X.image fun x ↦ idx π.num x) →
      idx π.num b ∈ X.image (fun x ↦ idx π.num x) → D ≤ π.linSize (X.image fun x ↦ idx π.num x)) :
    ∑ X ∈ s, ‖E.affineCellTerm hG a b o F F' X‖ ≤ K := by
  let f (X : Finset (Fin 4 → ℤ)) : Finset π.Idx := X.image fun x ↦ idx π.num x
  let p (Y : Finset π.Idx) := Y ∈ Cubes.domains π.num ∧ idx π.num b ∈ Y
  let g (Y : Finset π.Idx) := ∑ z ∈ c.pointsIn (π.sites (idx π.num b)),
    ‖E.mixedAffineForm hG a (idx n o) F F' Y z‖
  have hi : Set.InjOn f s := (CubeGrid.injOn_image_cellLifts hR).mono (coe_subset.2 hs)
  calc ∑ X ∈ s, ‖E.affineCellTerm hG a b o F F' X‖ ≤ ∑ X ∈ s, if p (f X) then g (f X) else 0 := by
        refine sum_le_sum fun X _ ↦ ?_
        unfold affineCellTerm
        dsimp only
        split_ifs
        · exact norm_sum_le _ _
        · exact norm_zero.le
    _ = ∑ Y ∈ (s.image f).filter p, g Y := by
        rw [sum_filter, sum_image hi]
    _ ≤ K := by
        rw [sum_comm]
        refine h _ fun Y hY ↦ ?_
        obtain ⟨hY, hp⟩ := mem_filter.1 hY
        obtain ⟨X, hX, rfl⟩ := mem_image.1 hY
        have hc := Cubes.mem_domains.1 hp.1
        exact ⟨hc, hp.2, hD X hX hc hp.2, (CubeGrid.mem_cellLifts.1 (hs hX)).2⟩

end

/-- **The contribution of a domain to a cell is symmetric in the two curvatures** (Supplement, the
proof of `lem:cell-identity`(iii)): the terms are analytic near the trivial pair. -/
theorem affineCellTerm_comm {n : ℕ} [NeZero n] {π c : CubeGrid n} {E : RegularFamily N π c}
    {hG : G.LieInput} {a : ℝ}
    (hE : ∀ X ∈ Cubes.domains π.num, ∀ z ∈ c.pointsIn (π.unionSites X),
      AnalyticAt ℂ (fun v : NearForms n hG ↦ E X (nearChart hG (a : ℂ) (π.unionSites X) v) z) 0)
    (b o : Fin 4 → ℤ) (F F' : Fin 4 → Fin 4 → Mat) (X : Finset (Fin 4 → ℤ)) :
    E.affineCellTerm hG a b o F F' X = E.affineCellTerm hG a b o F' F X := by
  unfold affineCellTerm
  dsimp only
  split_ifs with hY
  swap
  · rfl
  refine sum_congr rfl fun z hz ↦ ?_
  have hz' : z ∈ c.pointsIn
      (π.unionSites (X.image fun x ↦ idx π.num x)) := by
    rw [CubeGrid.mem_pointsIn, CubeGrid.mem_unionSites,
      CubeGrid.mem_sites.1 (CubeGrid.mem_pointsIn.1 hz)]
    exact hY.2
  exact ((hE _ hY.1 z hz').contDiffAt (n := 2)).isSymmSndFDerivAt (by simp) _ _

/-- Special case of `RegularFamily.affineCellTerm_comm`. -/
theorem IsNearRegular.affineCellTerm_comm {n : ℕ} [NeZero n] {π c : CubeGrid n}
    {E : RegularFamily N π c} {hG : G.LieInput} {a : ℝ} (hE : E.IsNearRegular hG (a : ℂ))
    (b o : Fin 4 → ℤ) (F F' : Fin 4 → Fin 4 → Mat) (X : Finset (Fin 4 → ℤ)) :
    E.affineCellTerm hG a b o F F' X = E.affineCellTerm hG a b o F' F X :=
  RegularFamily.affineCellTerm_comm hE.analyticAt b o F F' X

/-- Special case of `RegularFamily.affineCellTerm_comm`. -/
theorem IsRegular.affineCellTerm_comm [NeZero N] [CompactSpace G.carrier]
    [ConnectedSpace G.carrier] {C : CubeSystem} {P : PairSpaceParams N C G}
    {P₀ : DerivedConstants P.setting.hG C.L} {j : ℕ} {hj : j ≤ C.k} {α₀ α₁ E₀ κ : ℝ}
    {E : RegularFamily N (C.pi j hj) (C.cells j hj)}
    (hE : E.IsRegular G (fun X ↦ pairSpace P j ((C.pi j hj).unionSites X) α₀ α₁ α₀) E₀ κ)
    (hP₀ : P₀.Good) (hP : P.setting.consts.SameNumbers P₀) (hL : 28 ≤ C.L)
    (hα₀ : 0 < α₀) (hα₁ : 0 < α₁) (b o : Fin 4 → ℤ) (F F' : Fin 4 → Fin 4 → Mat)
    (X : Finset (Fin 4 → ℤ)) :
    E.affineCellTerm P.setting.hG (C.spacing 0) b o F F' X =
      E.affineCellTerm P.setting.hG (C.spacing 0) b o F' F X :=
  RegularFamily.affineCellTerm_comm (fun X hX _ hz ↦ hE.analyticAt_nearChart_term hX hz
    (eventually_nearChart_mem_pairSpace hP₀ hP hL hα₀ hα₁ hj X)) b o F F' X

end RegularFamily

/-- The Hessian of the action on the affine fields is complex bilinear in the two curvatures. -/
theorem isBilinearMap_sum_ntr_mul {N : ℕ} (t : ℂ) :
    IsBilinearMap ℂ fun F F' : Fin 4 → Fin 4 → Matrix (Fin N) (Fin N) ℂ ↦
      t * ∑ μ : Fin 4, ∑ ν : Fin 4, if μ < ν then ntr (F μ ν * F' μ ν) else 0 := by
  have hi (p : Prop) [Decidable p] (x y : ℂ) :
      (if p then x + y else 0) = (if p then x else 0) + if p then y else 0 := by
    split_ifs <;> simp
  have hm (p : Prop) [Decidable p] (r x : ℂ) :
      (if p then r * x else 0) = r * if p then x else 0 := by
    split_ifs <;> simp
  simp only [← ntrL_apply]
  constructor <;> intros <;>
    simp only [Pi.add_apply, Pi.smul_apply, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
      map_add, map_smul, smul_eq_mul, hi, hm, sum_add_distrib, ← mul_sum] <;> ring

/-! ### Real and complex curvatures -/

section

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable (G) in
/-- The antisymmetric families `F̂` of elements of `𝔤`, the curvatures of the affine fields in
Core `lem:cell-energy`. -/
def realCurvatures : AddSubmonoid (Fin 4 → Fin 4 → Mat) where
  carrier := {F | (∀ μ ν, F μ ν ∈ G.lie) ∧ ∀ μ ν, F ν μ = -F μ ν}
  zero_mem' := ⟨fun _ _ ↦ G.zero_mem_lie, fun _ _ ↦ neg_zero.symm⟩
  add_mem' h h' := ⟨fun μ ν ↦ G.lieInput_of_compactSpace.add_mem _ (h.1 μ ν) _ (h'.1 μ ν),
    fun μ ν ↦ (congrArg₂ _ (h.2 μ ν) (h'.2 μ ν)).trans (neg_add _ _).symm⟩

/-- An antisymmetric family of elements of `𝔤ᶜ` is a complex combination of real ones. -/
theorem mem_span_realCurvatures {F : Fin 4 → Fin 4 → Mat} (hF : ∀ μ ν, F μ ν ∈ G.lieC)
    (hs : ∀ μ ν, F ν μ = -F μ ν) :
    F ∈ Submodule.span ℂ (realCurvatures G : Set (Fin 4 → Fin 4 → Mat)) := by
  have hre : (fun μ ν ↦ (ℜ (F μ ν) : Mat)) ∈ realCurvatures G :=
    ⟨fun μ ν ↦ (GaugeGroup.mem_lieC_iff.1 (hF μ ν)).1, fun μ ν ↦ by simp [hs μ ν]⟩
  have him : (fun μ ν ↦ (ℑ (F μ ν) : Mat)) ∈ realCurvatures G :=
    ⟨fun μ ν ↦ (GaugeGroup.mem_lieC_iff.1 (hF μ ν)).2, fun μ ν ↦ by simp [hs μ ν]⟩
  convert Submodule.add_mem _ (Submodule.subset_span hre)
    (Submodule.smul_mem _ Complex.I (Submodule.subset_span him)) using 1
  funext μ ν
  exact (realPart_add_I_smul_imaginaryPart (F μ ν)).symm

end

/-! ### The limit along the covers -/

section

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
  [ConnectedSpace G.carrier] {C : CubeSystem}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

local notation "T" C:arg m:arg =>
  CubeSystem.onTorus C (Scales.mT (CubeSystem.toScales C) + m) (Nat.le_add_right _ _)

omit [NeZero N] [CompactSpace G.carrier] [ConnectedSpace G.carrier] in
/-- The number of cubes of a scale on the cover `m` is at least `m`. -/
theorem le_num_onTorus {j : ℕ} (hj : j ≤ C.k) (m : ℕ) : m ≤ ((T C m).pi j hj).num := by
  change m ≤ 2 * C.L ^ (C.mT + m + C.k - (C.eM + j))
  have := Nat.lt_pow_self (n := C.mT + m + C.k - (C.eM + j)) C.one_lt_L
  have := C.eM_le_mT
  omega

/-- The bound of Core `lem:cell-energy` tends to zero as the torus grows. -/
theorem tendsto_cellEnergy_bound {j : ℕ} (hj : j ≤ C.k) (A M a : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun m ↦ A * (M ^ 8 * ((T C m).cellNum j : ℝ) ^ 8 *
        Real.exp (-δ * (T C m).cellNum j) +
      M ^ 10 * Real.exp (-δ * ((C.L : ℝ) ^ C.k * (ellT C.L (C.mT + m) / 2) / C.L ^ j))) * a)
      atTop (𝓝 0) := by
  have hn : Tendsto (fun m ↦ ((T C m).cellNum j : ℝ)) atTop atTop := by
    refine tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun m ↦ ?_) tendsto_id)
    change m ≤ 2 * C.L ^ (C.mT + m + C.k - j)
    have := Nat.lt_pow_self (n := C.mT + m + C.k - j) C.one_lt_L
    omega
  have hℓ (m : ℕ) : (C.L : ℝ) ^ C.k * (ellT C.L (C.mT + m) / 2) / C.L ^ j =
      (T C m).cellNum j / 2 := by
    have h := (T C m).toScales.L_pow_mul_cellNum (j := j) (Nat.le_add_left_of_le hj)
    have h' : (C.L : ℝ) ^ j * (T C m).cellNum j = 2 * (C.L : ℝ) ^ (C.mT + m + C.k) := by
      exact_mod_cast h
    have hL : (0 : ℝ) < C.L := Nat.cast_pos.2 C.L_pos
    rw [div_eq_iff (by positivity), ellT]
    linear_combination (-1 / 2 : ℝ) * h'
  simp only [hℓ]
  have h₁ := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 8 δ hδ).comp hn
  have h₂ := Real.tendsto_exp_neg_atTop_nhds_zero.comp
    ((hn.atTop_div_const two_pos).const_mul_atTop hδ)
  have h := (((h₁.const_mul (M ^ 8)).add (h₂.const_mul (M ^ 10))).const_mul A).mul_const a
  simp only [mul_zero, add_zero, zero_mul] at h
  refine h.congr fun m ↦ ?_
  simp only [Function.comp_apply, neg_mul, mul_assoc]
  norm_cast

omit [NeZero N] [CompactSpace G.carrier] [ConnectedSpace G.carrier] in
/-- **The sum over the domains of the infinite lattice as a limit of sums over the covers**
(Supplement, the proof of `lem:cell-identity`(iii)). Let terms `t m X` on the covers be equal to
`H X` for the sets `X` in a box of radius `R` about `b` with `4 (R + 1)` less than the number of
cubes, and let the lifts of linear size at least `D` have sums of norms at most `K e^{-δ D}`. If the
sums over all lifts tend to `a`, then `H` has the sum `a`. The lifts outside the box of radius
`num / 4 - 2` have linear size greater than `num / 4 - 3`. -/
theorem hasSum_of_tendsto_sum_cellLifts {j : ℕ} (hj : j ≤ C.k) {b : Fin 4 → ℤ}
    {t : ℕ → Finset (Fin 4 → ℤ) → ℂ} {H : Finset (Fin 4 → ℤ) → ℂ} {a : ℂ} {K δ : ℝ} (hδ : 0 < δ)
    (hH : ∀ (m R : ℕ) (X : Finset (Fin 4 → ℤ)), X ⊆ box b R →
      4 * (R + 1) < ((T C m).pi j hj).num → t m X = H X)
    (htail : ∀ᶠ m in atTop, ∀ (D : ℝ), ∀ s ⊆ ((T C m).pi j hj).cellLifts b
        (((T C m).pi j hj).num / 4)
        (siteBox (((T C m).pi j hj).centre (fun μ ↦ b μ)) ((T C m).size / 4)),
      (∀ X ∈ s, Cubes.IsConn (X.image fun x μ ↦ (x μ : ZMod ((T C m).pi j hj).num)) →
        (fun μ ↦ (b μ : ZMod ((T C m).pi j hj).num)) ∈
          X.image (fun x μ ↦ (x μ : ZMod ((T C m).pi j hj).num)) →
        D ≤ ((T C m).pi j hj).linSize
          (X.image fun x μ ↦ (x μ : ZMod ((T C m).pi j hj).num))) →
      ∑ X ∈ s, ‖t m X‖ ≤ K * Real.exp (-δ * D))
    (hsum : Tendsto (fun m ↦ ∑ X ∈ ((T C m).pi j hj).cellLifts b (((T C m).pi j hj).num / 4)
      (siteBox (((T C m).pi j hj).centre (fun μ ↦ b μ)) ((T C m).size / 4)), t m X)
      atTop (𝓝 a)) : HasSum H a := by
  let num (m : ℕ) := ((T C m).pi j hj).num
  let r (m : ℕ) := num m / 4 - 3
  let B (m : ℕ) := (box b (r m + 1)).powerset
  have hnum : Tendsto num atTop atTop := tendsto_atTop_mono (le_num_onTorus hj) tendsto_id
  have hr : Tendsto r atTop atTop :=
    (tendsto_sub_atTop_nat 3).comp ((Nat.tendsto_div_const_atTop four_ne_zero).comp hnum)
  have hpos : ∀ᶠ m in atTop, 32 ≤ num m := hnum.eventually_ge_atTop 32
  have hbox {m : ℕ} (hm : 32 ≤ num m) : 4 * (r m + 1 + 1) < num m := by unfold r; omega
  have hBL : ∀ᶠ m in atTop, B m ⊆ ((T C m).pi j hj).cellLifts b (num m / 4)
      (siteBox (((T C m).pi j hj).centre (fun μ ↦ b μ)) ((T C m).size / 4)) := by
    filter_upwards [hpos] with m hm
    exact CubeGrid.powerset_subset_cellLifts (hbox hm).le (by unfold r; omega)
  have hB : Tendsto B atTop atTop := by
    refine tendsto_atTop.2 fun s ↦ ?_
    obtain ⟨R, hR⟩ := exists_subset_piFinset_Icc b (s.biUnion id)
    filter_upwards [hr.eventually_ge_atTop R] with m hm X hX
    exact mem_powerset.2 ((subset_biUnion_of_mem id hX).trans
      (hR.trans (piFinset_Icc_subset_of_le b (by omega))))
  refine hasSum_of_tendsto_sum (K := K * Real.exp (-δ * 0)) hB hBL ?_ ?_ ?_ hsum
  · filter_upwards [hpos] with m hm X hX
    exact hH m _ X (mem_powerset.1 hX) (hbox hm)
  · filter_upwards [htail, hBL] with m hm hb
    exact hm 0 _ hb fun _ _ _ _ ↦ CubeGrid.linSize_nonneg _
  · have hexp : Tendsto (fun m ↦ K * Real.exp (-δ * r m)) atTop (𝓝 0) := by
      have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp
        ((tendsto_natCast_atTop_atTop (R := ℝ).comp hr).const_mul_atTop hδ)
      simpa only [Function.comp_def, neg_mul, mul_zero] using h.const_mul K
    refine squeeze_zero_norm' ?_ hexp
    filter_upwards [htail, hpos] with m hm hm'
    refine (norm_sum_le _ _).trans (hm _ _ sdiff_subset fun X hX hconn hb ↦ ?_)
    obtain ⟨hX, hXB⟩ := mem_sdiff.1 hX
    exact (CubeGrid.lt_linSize_of_not_subset (by omega : 2 * (num m / 4) < num m)
      (CubeGrid.mem_cellLifts.1 hX).1 (fun h ↦ hXB (mem_powerset.2 h)) hconn hb).le

variable (hsimple : G.IsSimple) (hL : 49 ≤ C.L) {j : ℕ} (hj : j + 1 ≤ C.k)
  (Φ : ∀ m : ℕ, StepFrame (T C m) G)
  (E : ∀ m : ℕ, ∀ i : ℕ, ∀ hi : i ≤ C.k, RegularFamily N ((T C m).pi i hi) ((T C m).cells i hi))
  {P₀ : DerivedConstants G.lieInput_of_compactSpace C.L} (hP₀ : P₀.Good)
  {βd Br : ℝ} {mc : ℕ} (hd : βd ≤ P₀.βb) (hP : ∀ m, (Φ m).Pd.HasNumbers P₀ βd Br mc)
  (hmin : ∀ m, (Φ m).c.minimiser.IsMinimalOrbit (Φ m).c.hr (Φ m).c.hG)
  {α₀ α₁ E₀ κ β : ℝ} (ha : 0 < α₀) (ha' : 0 < α₁) (hκ : polarisationKappa ≤ κ)
  (hn : ∀ m, (Φ m).c.ᾱ₀ = α₀ ∧ (Φ m).c.ᾱ₁ = α₁ ∧ (Φ m).c.κ = κ ∧ (Φ m).ref = (Φ 0).ref)
  (hδ : (C.M : ℝ)⁻¹ ≤ (Φ 0).ref.δ₆)
  {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) (hsr : ∀ m, (E m (j + 1) hj).IsSmallRegular (Φ m).Pd ρ₀ E₀ κ)
  (hnr : ∀ m, (E m (j + 1) hj).IsNearRegular (Φ m).c.hG (C.spacing 0 : ℂ))
  {𝔇 : ∀ m : ℕ, PairSets N ((T C m).pi (j + 1) hj)}
  (hol : ∀ m, ∀ X ∈ Cubes.domains ((T C m).pi (j + 1) hj).num,
    ∀ z ∈ ((T C m).cells (j + 1) hj).pointsIn (((T C m).pi (j + 1) hj).unionSites X),
      PairOn.HolomorphicAlong G Set.univ (𝔇 m X) fun q ↦ E m (j + 1) hj X q z)
  (hbd : ∀ m, ∀ X ∈ Cubes.domains ((T C m).pi (j + 1) hj).num,
    ∀ z ∈ ((T C m).cells (j + 1) hj).pointsIn (((T C m).pi (j + 1) hj).unionSites X),
      ∀ q ∈ 𝔇 m X, ‖E m (j + 1) hj X q z‖ ≤
        E₀ * Real.exp (-κ * ((T C m).pi (j + 1) hj).linSize X))
  {ρ : ℝ} (hρ : 0 < ρ)
  (hmem : ∀ m, ∀ X ∈ Cubes.domains ((T C m).pi (j + 1) hj).num,
    ∀ {v : Form1 N (T C m).size × Form1 N (T C m).size},
    IsNearSize G (T C m).toScales (((T C m).pi (j + 1) hj).unionSites X) (j + 1) βd ρ v →
    nearPair (C.spacing 0 : ℂ) (((T C m).pi (j + 1) hj).unionSites X) v.1 v.2 ∈ 𝔇 m X)
  (hcov : ∀ m, (Φ m).c.IsCovariantFamily hj (E m (j + 1) hj))
  (href : ∀ m, (Φ m).ℓr = ellT C.L (C.mT + m) / 2)
  (hc : ∀ m, (Φ m).IsCoefficient (E m) E₀ β (j + 1) hj)
  (b o : Fin 4 → ℤ) (ho : ∀ m, (fun μ ↦ ↑(o μ)) ∈
    ((T C m).pi (j + 1) hj).sites (fun μ ↦ b μ))

include hsimple hL hP₀ hd hP hmin ha ha' hκ hn hδ hρ₀ hsr hcov href hc ho

/-- **The energy of an affine field in a cell tends to zero along the covers** (Supplement, the
proof of `lem:cell-identity`(iii), by Core `lem:cell-energy`): the coefficient has half the period
as its reference length on every cover. -/
theorem tendsto_cellEnergy_onTorus {F : Fin 4 → Fin 4 → Mat} (hF : ∀ μ ν, F μ ν ∈ G.lie)
    (hs : ∀ μ ν, F ν μ = -F μ ν) :
    Tendsto (fun m ↦ (E m (j + 1) hj).cellEnergy (C.spacing 0) (Φ m).c.hG β
      (siteBox (((T C m).pi (j + 1) hj).centre (idx ((T C m).pi (j + 1) hj).num b))
        ((T C m).size / 4))
      (((T C m).pi (j + 1) hj).sites (idx ((T C m).pi (j + 1) hj).num b))
      (idx (T C m).size o) F) atTop (𝓝 0) := by
  let K₉ : ℝ := N * ((Φ 0).ref.Cs * (C.M : ℝ) ^ 6 *
    Cover.polC9 (Φ 0).ref.a₆ (Φ 0).ref.C₂₀ (Φ 0).ref.δ₆ (Φ 0).ref.Ct α₀ α₁ 1 C.M)
  have hcoeff (m : ℕ) : (Φ m).c.IsRefCoeff K₉ ((C.L : ℝ) ^ C.k * (Φ m).ℓr) hj
      (E m (j + 1) hj) E₀ β := by
    obtain ⟨h₀, h₁, h₂, h₃⟩ := hn m
    have h := (hc m).isRefCoeff_of_isSmallRegular (C := T C m) (Φ := Φ m) hsimple hP₀
      (hP m).sameNumbers ((hP m).βd_eq.trans_le hd) ((by norm_num : 28 ≤ 49).trans hL) (hmin m)
      (h₃ ▸ hδ) hρ₀ (h₀ ▸ ha) (h₁ ▸ ha') (h₂ ▸ le_polarisationKappa.trans hκ) (hsr m) (hcov m)
    rwa [h₀, h₁, h₃] at h
  obtain ⟨Ce, δ, hδ₀, H⟩ := exists_norm_cellEnergy_le_of_isSmallRegular hsimple hL hP₀ hd Br mc
    C.eM hρ₀ hκ K₉
  refine squeeze_zero_norm' ?_ (((tendsto_cellEnergy_bound hj (Ce * E₀) C.M
    (C.spacing (j + 1) ^ 4) hδ₀).mul_const (‖F‖ ^ 2)).trans_eq (by rw [zero_mul]))
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hLr : (49 : ℝ) ≤ C.L := by exact_mod_cast hL
  have hsize : ((T C m).size : ℝ) = (C.L : ℝ) ^ C.k * (2 * (C.L : ℝ) ^ (C.mT + m)) := by
    change ((2 * C.L ^ (C.mT + m + C.k) : ℕ) : ℝ) = _
    push_cast
    ring
  have hM : 32 * (C.M : ℝ) ≤ (C.L : ℝ) ^ (C.mT + m) := by
    have h₁ : (C.M : ℝ) ≤ (C.L : ℝ) ^ C.mT := by
      exact_mod_cast Nat.pow_le_pow_right C.L_pos C.eM_le_mT
    have h₂ : (32 : ℝ) ≤ (C.L : ℝ) ^ m :=
      ((by linarith : (32 : ℝ) ≤ C.L)).trans (le_self_pow₀ (by linarith) (by omega))
    rw [pow_add, mul_comm]
    gcongr
  have h := H (T C m) rfl rfl (Φ m).c (hmin m) (Φ m).Pd (hP m) hj (E m (j + 1) hj) (hsr m) (hcov m)
    (ℓr := (C.L : ℝ) ^ C.k * (Φ m).ℓr) (by
      rw [href, ellT, mul_div_cancel_left₀ _ two_ne_zero, mul_comm ((C.L : ℝ) ^ C.k)]
      exact mul_le_mul_of_nonneg_right hM (by positivity)) (by
      rw [href, ellT, hsize, mul_div_cancel_left₀ _ two_ne_zero]
      gcongr
      linarith [show 0 ≤ (C.L : ℝ) ^ (C.mT + m) by positivity]) (hcoeff m) _ _ (ho m) hF
    (fun μ ν ↦ hs μ ν) (fun μ ν ↦ (norm_le_pi_norm (F μ) ν).trans (norm_le_pi_norm F μ))
  rw [href] at h
  exact h

section Classes

variable {𝒮 : ∀ m : ℕ, ∀ X, Set (RetainedSmallField.PairOn (N := N) (Φ m).D₀.toSeqDom X)}
  (hnear : ∀ m, ∀ X ∈ Cubes.domains ((T C m).pi (j + 1) hj).num,
    ∀ᶠ v in 𝓝 (0 : NearForms (T C m).size (Φ m).c.hG),
      pairOnEquiv ((Φ m).D₀.ef_preimage_toTorus (((T C m).pi (j + 1) hj).unionSites X))
        (nearChart (Φ m).c.hG (C.spacing 0) _ v) ∈
          𝒮 m ((T C m).toTorus (((T C m).pi (j + 1) hj).unionSites X)))
  (hag : ∀ m, Cover.AgreeOnClasses (S := (Φ m).D₀.toSeqDom)
    (S' := (Φ (m + 1)).D₀.toSeqDom) (d := 1)
    (C.isCover_onTorus_succ (a := m) (Φ m).D₀ (Φ (m + 1)).D₀) (j + 1) (𝒮 m) (𝒮 (m + 1))
    (regularTermFamily (Φ m).D₀ (E m) (j + 1))
    (regularTermFamily (Φ (m + 1)).D₀ (E (m + 1)) (j + 1)))

include hag hnear hnr hol hbd hρ hmem

/-- **The cell identity at one real curvature** (Supplement, the proof of `lem:cell-identity`(iii)):
the case `F' = F` with values in `𝔤`. The agreement `hag` on classes `𝒮 m`, the pairs `hnear` near
the trivial pair in these classes, and the coefficient `hc` are assumed, as in
`cellIdentity_infiniteVolume_of_isSmallRegular_of_agreeOnClasses`. -/
theorem exists_hasSum_affineCellTerm_self_of_agreeOnClasses {F : Fin 4 → Fin 4 → Mat}
    (hF : ∀ μ ν, F μ ν ∈ G.lie)
    (hs : ∀ μ ν, F ν μ = -F μ ν) :
    ∃ H : Finset (Fin 4 → ℤ) → ℂ,
      (∀ X, ∀ᶠ m in atTop, (E m (j + 1) hj).affineCellTerm (Φ m).c.hG
        (C.spacing 0) b o F F X = H X) ∧
      HasSum H ((β : ℂ) * ((C.M : ℂ) ^ 4 * (C.spacing (j + 1) : ℂ) ^ 4 *
        ∑ μ : Fin 4, ∑ ν : Fin 4, if μ < ν then ntr (F μ ν * F μ ν) else 0)) := by
  have hFc (μ ν) : F μ ν ∈ G.lieC := G.lie_subset_lieC (hF μ ν)
  obtain ⟨H, hH⟩ := exists_eventually_affineCellTerm_eq_of_agreeOnClasses hj Φ E hnear hag b o ho
    F F
  refine ⟨H, hH, ?_⟩
  have hnum := tendsto_atTop_mono (le_num_onTorus (C := C) hj) tendsto_id
  have h32 : ∀ᶠ m in atTop, 32 * ((T C m).pi (j + 1) hj).side ≤ (T C m).size := by
    filter_upwards [hnum.eventually_ge_atTop 32] with m hm
    exact (mul_comm _ _).trans_le ((Nat.mul_le_mul_left _ hm).trans_eq
      ((T C m).pi (j + 1) hj).side_mul_num)
  have hhalf (m : ℕ) : 2 * (((T C m).pi (j + 1) hj).num / 4) < ((T C m).pi (j + 1) hj).num := by
    have := NeZero.pos ((T C m).pi (j + 1) hj).num
    omega
  have hκ' : kappaC + 1 < κ := by
    unfold polarisationKappa at hκ
    unfold kappaC
    linarith
  refine hasSum_of_tendsto_sum_cellLifts hj (b := b) (by linarith : 0 < κ - kappaC - 1)
    (t := fun m ↦ (E m (j + 1) hj).affineCellTerm (Φ m).c.hG (C.spacing 0) b o F F)
    (K := 1024 * PolymerGrid.D7 * ρ⁻¹ ^ 2 * E₀ * (C.M : ℝ) ^ 6 *
      (C.spacing (j + 1) ^ 4 * ‖F‖ * ‖F‖)) (fun m R X hX hR ↦ ?_) ?_ ?_
  · obtain ⟨m', hm', hle⟩ := ((hH X).and (eventually_ge_atTop m)).exists
    exact (affineCellTerm_eq_of_le_of_subset_of_agreeOnClasses hj Φ E hnear hag b o ho F F hX hR
      hle).symm.trans hm'
  · filter_upwards [h32] with m hm D s hsL hD
    refine RegularFamily.sum_norm_affineCellTerm_le (hhalf m) (fun s' hs' ↦ ?_) hsL hD
    -- the tail of Supplement `lem:cell-identity`(i), with one constant on all covers
    refine (RegularFamily.sum_norm_mixedAffineForm_le (C := T C m) (hol m) (hbd m) hm (Φ m).c.hG
      hκ'.le hρ (hmem m) (ho m) hFc hFc hs').trans_eq ?_
    change _ * (C.M : ℝ) ^ 6 * _ * C.spacing (j + 1) ^ 4 * ‖F‖ * ‖F‖ = _
    ring
  · have h := (tendsto_cellEnergy_onTorus hsimple hL hj Φ E hP₀ hd hP hmin ha ha' hκ hn hδ hρ₀ hsr
      hcov href hc b o ho hF hs).add_const ((β : ℂ) * ((C.M : ℂ) ^ 4 * (C.spacing (j + 1) : ℂ) ^ 4 *
        ∑ μ : Fin 4, ∑ ν : Fin 4, if μ < ν then ntr (F μ ν * F μ ν) else 0))
    rw [zero_add] at h
    refine h.congr' ?_
    filter_upwards [h32] with m hm
    have e := (hnr m).cellEnergy_eq_sum_affineCellTerm (C := T C m) hm β b o (ho m) le_rfl
      (hhalf m) hF hs
    exact eq_sub_iff_add_eq.1 e

omit b o ho in
/-- **The cell identity in infinite volume for the families of either kind** (Supplement
`lem:cell-identity`(iii), with the action evaluated by (ii)). The proof reads a family `E m` of a
cover near the trivial pair only:
* at the pairs of the small fields it is regular and covariant (`hsr`, `hcov`), for the energy of
  Core `lem:cell-energy`;
* in the chart of the pairs it is analytic without a part of the first order (`hnr`);
* on sets `𝔇 m X` which contain the pairs of the size `ρ` it is holomorphic along the families of
  pairs and bounded (`hol`, `hbd`, `hmem`), for the tail of `lem:cell-identity`(i);
* the families of consecutive covers agree on classes `𝒮 m` (`hag`), which are any sets of pairs
  that contain those of a neighbourhood of the trivial pair (`hnear`; the neighbourhood can depend
  on the cover and on the domain).
The radii `ρ₀`, `ρ` are those of all covers.

Assumed here: the agreement `hag` (Core `eq:small-domain-agreement`, expected from [WL]
`lem:infinite-volume`(ii)), the pairs near the trivial pair in the classes (`hnear`, `hmem`,
expected from Supplement `lem:free-field-pairs`), the covariance `hcov` of the sum of each family
(property (iv) of Core `def:regular-terms` and `def:derived-terms`), and the coefficient `hc` of
each family with the reference length `href`, half the period (expected from [WL]
`eq:beta-definition`). -/
theorem cellIdentity_infiniteVolume_of_isSmallRegular_of_agreeOnClasses
    (b o : Fin 4 → ℤ) (ho : ∀ m, (fun μ ↦ ↑(o μ)) ∈ ((T C m).pi (j + 1) hj).sites
      (fun μ ↦ b μ)) (F F' : Fin 4 → Fin 4 → Mat)
    (hF : ∀ μ ν, F μ ν ∈ G.lieC) (hF' : ∀ μ ν, F' μ ν ∈ G.lieC)
    (hs : ∀ μ ν, F ν μ = -F μ ν) (hs' : ∀ μ ν, F' ν μ = -F' μ ν) :
    ∃ H : Finset (Fin 4 → ℤ) → ℂ,
      (∀ X, ∀ᶠ m in atTop, (E m (j + 1) hj).affineCellTerm (Φ m).c.hG
        (C.spacing 0) b o F F' X = H X) ∧
      HasSum H ((β : ℂ) * ((C.M : ℂ) ^ 4 * (C.spacing (j + 1) : ℂ) ^ 4 *
        ∑ μ : Fin 4, ∑ ν : Fin 4, if μ < ν then ntr (F μ ν * F' μ ν) else 0)) := by
  have hA := isBilinearMap_sum_ntr_mul (N := N)
    ((β : ℂ) * ((C.M : ℂ) ^ 4 * (C.spacing (j + 1) : ℂ) ^ 4))
  simp only [mul_assoc (β : ℂ)] at hA
  refine exists_hasSum_of_mem_span (W := realCurvatures G)
    (fun m X ↦ (E m (j + 1) hj).isBilinearMap_affineCellTerm (Φ m).c.hG (C.spacing 0) b o X) hA
    (fun m X F F' ↦ (hnr m).affineCellTerm_comm b o F F' X)
    (fun F F' ↦ by simp only [ntr, Matrix.trace_mul_comm (F _ _)])
    (fun F h ↦ exists_hasSum_affineCellTerm_self_of_agreeOnClasses hsimple hL hj Φ E hP₀ hd hP
      hmin ha ha' hκ hn hδ hρ₀ hsr hnr hol hbd hρ hmem hcov href hc b o ho hnear hag h.1 h.2)
    (mem_span_realCurvatures hF hs) (mem_span_realCurvatures hF' hs')

end Classes

variable (hag : ∀ m, Cover.AgreeOnSmallDomains (S := (Φ m).D₀.toSeqDom)
  (S' := (Φ (m + 1)).D₀.toSeqDom) (d := 1)
  (C.isCover_onTorus_succ (a := m) (Φ m).D₀ (Φ (m + 1)).D₀)
  (Φ m).Q₀ (Φ (m + 1)).Q₀ (j + 1) α₀ α₁
  (regularTermFamily (Φ m).D₀ (E m) (j + 1))
  (regularTermFamily (Φ (m + 1)).D₀ (E (m + 1)) (j + 1)))

include hag hnr hol hbd hρ hmem

omit b o ho in
/-- **The cell identity in infinite volume for the families of either kind** (Supplement
`lem:cell-identity`(iii), with the action evaluated by (ii)). It is the case of
`cellIdentity_infiniteVolume_of_isSmallRegular_of_agreeOnClasses` with the agreement `hag` at all
pairs of the spaces `𝔘^c_j(X; α₀, α₁)`, which contain the pairs near the trivial pair by Core
`prop:space-stability`(ii). See `cellIdentity_infiniteVolume` for the regular terms and
`cellIdentity_infiniteVolume_of_isRegularAlong` for the second family; the agreement `hag` and the
coefficients `hc` are assumed as there. -/
theorem cellIdentity_infiniteVolume_of_isSmallRegular
    (b o : Fin 4 → ℤ) (ho : ∀ m, (fun μ ↦ ↑(o μ)) ∈ ((T C m).pi (j + 1) hj).sites
      (fun μ ↦ b μ)) (F F' : Fin 4 → Fin 4 → Mat)
    (hF : ∀ μ ν, F μ ν ∈ G.lieC) (hF' : ∀ μ ν, F' μ ν ∈ G.lieC)
    (hs : ∀ μ ν, F ν μ = -F μ ν) (hs' : ∀ μ ν, F' ν μ = -F' μ ν) :
    ∃ H : Finset (Fin 4 → ℤ) → ℂ,
      (∀ X, ∀ᶠ m in atTop, (E m (j + 1) hj).affineCellTerm (Φ m).c.hG
        (C.spacing 0) b o F F' X = H X) ∧
      HasSum H ((β : ℂ) * ((C.M : ℂ) ^ 4 * (C.spacing (j + 1) : ℂ) ^ 4 *
        ∑ μ : Fin 4, ∑ ν : Fin 4, if μ < ν then ntr (F μ ν * F' μ ν) else 0)) :=
  cellIdentity_infiniteVolume_of_isSmallRegular_of_agreeOnClasses hsimple hL hj Φ E hP₀ hd hP hmin
    ha ha' hκ hn hδ hρ₀ hsr hnr hol hbd hρ hmem hcov href hc
    (𝒮 := fun m X ↦ pairSpace₂ (Φ m).Q₀ (j + 1) X α₀ α₁)
    (fun m _ _ ↦ (Φ m).eventually_nearChart_mem ((by norm_num : 28 ≤ 49).trans hL) hP₀
      (hP m).sameNumbers ha ha' hj _)
    (fun m ↦ Cover.agreeOnClasses_pairSpace_iff.2 (hag m)) b o ho F F' hF hF' hs hs'

end

section

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
  [ConnectedSpace G.carrier] {C : CubeSystem}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

local notation "T" m => C.onTorus (C.mT + m) (Nat.le_add_right _ _)

/-- **The cell identity in infinite volume**, Supplement `lem:cell-identity`(iii), with the action
evaluated by (ii), for the regular terms of the first kind. The cell terms of the covers stabilise
at each finite set of cube indices, and the stable values have the sum `β` times the Hessian of the
action. The coefficient of [WL] `eq:beta-definition` has reference length half the period, and the
curvatures `F`, `F'` have values in `𝔤ᶜ`.

Assumed here: the agreement `hag` of the families of consecutive covers on small domains (Core
`eq:small-domain-agreement`, expected from [WL] `lem:infinite-volume`(ii)) and the coefficient `hc`
of each family with the reference length `href` (expected from [WL] `eq:beta-definition`). -/
theorem cellIdentity_infiniteVolume (hsimple : G.IsSimple) (hL : 49 ≤ C.L)
    {j : ℕ} (hj : j + 1 ≤ C.k)
    (Φ : ∀ m : ℕ, StepFrame (T m) G)
    (E : ∀ m : ℕ, ∀ i : ℕ, ∀ hi : i ≤ C.k, RegularFamily N ((T m).pi i hi) ((T m).cells i hi))
    {P₀ : DerivedConstants G.lieInput_of_compactSpace C.L} (hP₀ : P₀.Good)
    {βd Br : ℝ} {mc : ℕ} (hd : βd ≤ P₀.βb) (hP : ∀ m, (Φ m).Pd.HasNumbers P₀ βd Br mc)
    (hmin : ∀ m, (Φ m).c.minimiser.IsMinimalOrbit (Φ m).c.hr (Φ m).c.hG)
    {α₀ α₁ E₀ κ β : ℝ} (ha : 0 < α₀) (ha' : 0 < α₁) (hκ : polarisationKappa ≤ κ)
    (hn : ∀ m, (Φ m).c.ᾱ₀ = α₀ ∧ (Φ m).c.ᾱ₁ = α₁ ∧ (Φ m).c.κ = κ ∧
      (Φ m).ref = (Φ 0).ref) (hδ : (C.M : ℝ)⁻¹ ≤ (Φ 0).ref.δ₆)
    (hr : ∀ m, (E m (j + 1) hj).IsRegular G (fun X ↦ pairSpace (Φ m).Pd (j + 1)
      (((T m).pi (j + 1) hj).unionSites X) α₀ α₁ α₀) E₀ κ)
    (hcov : ∀ m, (Φ m).c.IsCovariantFamily hj (E m (j + 1) hj))
    (hag : ∀ m, Cover.AgreeOnSmallDomains (S := (Φ m).D₀.toSeqDom)
      (S' := (Φ (m + 1)).D₀.toSeqDom) (d := 1)
      (C.isCover_onTorus_succ (a := m) (Φ m).D₀ (Φ (m + 1)).D₀)
      (Φ m).Q₀ (Φ (m + 1)).Q₀ (j + 1) α₀ α₁
      (regularTermFamily (Φ m).D₀ (E m) (j + 1))
      (regularTermFamily (Φ (m + 1)).D₀ (E (m + 1)) (j + 1)))
    (href : ∀ m, (Φ m).ℓr = ellT C.L (C.mT + m) / 2)
    (hc : ∀ m, (Φ m).IsCoefficient (E m) E₀ β (j + 1) hj)
    (b o : Fin 4 → ℤ) (ho : ∀ m, (fun μ ↦ ↑(o μ)) ∈ ((T m).pi (j + 1) hj).sites
      (fun μ ↦ b μ)) (F F' : Fin 4 → Fin 4 → Mat)
    (hF : ∀ μ ν, F μ ν ∈ G.lieC) (hF' : ∀ μ ν, F' μ ν ∈ G.lieC)
    (hs : ∀ μ ν, F ν μ = -F μ ν) (hs' : ∀ μ ν, F' ν μ = -F' μ ν) :
    ∃ H : Finset (Fin 4 → ℤ) → ℂ,
      (∀ X, ∀ᶠ m in atTop, (E m (j + 1) hj).affineCellTerm (Φ m).c.hG
        (C.spacing 0) b o F F' X = H X) ∧
      HasSum H ((β : ℂ) * ((C.M : ℂ) ^ 4 * (C.spacing (j + 1) : ℂ) ^ 4 *
        ∑ μ : Fin 4, ∑ ν : Fin 4, if μ < ν then ntr (F μ ν * F' μ ν) else 0)) := by
  have hL' : 28 ≤ C.L := (by norm_num : 28 ≤ 49).trans hL
  have hP' (m) := (hP m).sameNumbers
  obtain ⟨a, c, ha₀, hc₀, H⟩ := exists_isSmallRegular G.lieInput_of_compactSpace C.seqDom P₀ hP₀
  obtain ⟨ρ, hρ, hm⟩ := exists_mem_pairSpace_of_isFieldOfSize hL' hP₀ ha ha'
  refine cellIdentity_infiniteVolume_of_isSmallRegular hsimple hL hj Φ E hP₀ hd hP hmin ha ha' hκ hn
    hδ (mul_pos hc₀ (lt_min (lt_min ha ha') ha₀))
    (fun m ↦ H (Φ m).Pd rfl (hP' m) hL' ha ha' (hr m))
    (fun m ↦ (hr m).isNearRegular hsimple
      (RegularFamily.eventually_nearChart_mem_pairSpace (C := T m) (P := (Φ m).Pd) hP₀ (hP' m) hL'
        ha ha' hj))
    (fun m X hX z hz ↦ ((hr m).holomorphicNear X hX z hz).holomorphicOn.holomorphicAlong)
    (fun m ↦ (hr m).norm_le) hρ (fun m X _ v hv ↦ ?_) hcov href hc hag b o ho F F' hF hF' hs hs'
  rw [← (hP m).βd_eq] at hv
  exact hm (Φ m).Pd rfl (hP' m) hj (fun i _ ↦ hv.fst_mem i.1 i.2) (fun _ ↦ rfl) hv.field
    (fun i ↦ hv.snd_mem i.val.1 i.val.2) hv.entry

end

end CoreLean.WilsonLoop
