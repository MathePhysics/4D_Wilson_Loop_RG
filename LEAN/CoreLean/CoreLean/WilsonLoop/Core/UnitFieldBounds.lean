module

public import CoreLean.FieldBoundsCongr
public import CoreLean.NearDerivNorm
public import CoreLean.WilsonLoop.Core.FamilyNearBounds
public import CoreLean.WilsonLoop.Core.L1Dist

/-!
# The numbers of `eq:shift-domain` of a real field, in lattice units

The number `‖A‖_X` of a field `A` on a domain `X` (upstream's `xNorm`) is the largest of the suprema
of `a_p |A|`, `a_p² |∇A|` and `a_p²` times the Hölder quotients of `∇A` over the bonds, plaquettes
and pairs of plaquettes in `X`. For a field with values in `𝔤` on our lattice this file has the same
bounds in the units of the fine lattice, as one number `m` (`HasUnitBounds`): `a_p L^p √N m` bounds
`‖A‖_X`.
The bounds add up under differences and follow from bounds in a weight.

## Main definitions

* `CoreLean.WilsonLoop.HasUnitBounds`: the bounds of a field on a set of sites.
* `CoreLean.WilsonLoop.DomainSeq.lieLift`: a field with values in `𝔤` as a field of upstream with
  values in `𝔤^c`.

## Main statements

* `CoreLean.WilsonLoop.DomainSeq.xNorm_lieLift_le`: the bound of `‖·‖_X`.
* `CoreLean.WilsonLoop.HasUnitBounds.of_weight`: the bounds from those in a weight.
* `CoreLean.WilsonLoop.norm_sub_le_d1_mul`: a function with bounded differences is Lipschitz.

## References

* Core `eq:shift-domain`, `lem:cell-energy` ("The fine field").
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop

open Finset Blocks LatticePaths GaugeGroup RetainedSmallField RetainedGauge PairConcrete
open Polarisation (nc)
open scoped Matrix.Norms.L2Operator

/-! ### Functions with bounded differences -/

section Lipschitz

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E]

/-- **A function with bounded differences is Lipschitz in the `ℓ¹`-distance of the torus.** The
form with the transports along a path is `ProductForm`'s for matrices; here the values are in any
normed group. -/
theorem norm_sub_le_d1_mul [NeZero n] {f : Site n → E} {K : ℝ}
    (h : ∀ ν x, ‖f (x + unit n ν) - f x‖ ≤ K) (x x' : Site n) : ‖f x' - f x‖ ≤ d1 x x' * K := by
  have h₁ (ν : Fin 4) (t : ℕ) (x : Site n) : ‖f (x + t • unit n ν) - f x‖ ≤ t * K := by
    induction t with
    | zero => simp
    | succ t ih =>
      have := norm_add_le (f (x + t • unit n ν + unit n ν) - f (x + t • unit n ν))
        (f (x + t • unit n ν) - f x)
      rw [sub_add_sub_cancel] at this
      rw [succ_nsmul, ← add_assoc]
      push_cast
      linarith [h ν (x + t • unit n ν)]
  have h₂ (ν : Fin 4) (t : ℤ) (x : Site n) : ‖f (x + t • unit n ν) - f x‖ ≤ t.natAbs * K := by
    obtain ⟨m, rfl | rfl⟩ := t.eq_nat_or_neg
    · simpa using h₁ ν m x
    · have := h₁ ν m (x + -(m : ℤ) • unit n ν)
      rw [norm_sub_rev]
      simpa using this
  have h₃ (m : Fin 4 → ℤ) (s : Finset (Fin 4)) :
      ‖f (x + ∑ ν ∈ s, m ν • unit n ν) - f x‖ ≤ (∑ ν ∈ s, ((m ν).natAbs : ℝ)) * K := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert ν s hν ih =>
      have := norm_add_le (f (x + ∑ ν ∈ s, m ν • unit n ν + m ν • unit n ν) -
        f (x + ∑ ν ∈ s, m ν • unit n ν)) (f (x + ∑ ν ∈ s, m ν • unit n ν) - f x)
      rw [sub_add_sub_cancel] at this
      rw [sum_insert hν, sum_insert hν, add_comm (m ν • _), ← add_assoc]
      linarith [h₂ ν (m ν) (x + ∑ ν ∈ s, m ν • unit n ν)]
  have hx : x + ∑ ν, nc (x' - x) ν • unit n ν = x' := by
    funext κ
    rw [Pi.add_apply, Finset.sum_apply, sum_eq_single κ]
    · simp [unit, nc]
    · intro ν _ hν; simp [unit, hν.symm]
    · simp
  have := h₃ (nc (x' - x)) univ
  rw [hx] at this
  refine this.trans_eq ?_
  rw [show d1 x x' = d1 x' x from sum_congr rfl fun ν _ ↦ cd_sub_comm _ _, d1, Nat.cast_sum]
  rfl

end Lipschitz

/-! ### The bounds in lattice units -/

variable {S : Scales}

/-- **The bounds of a field in the units of the level `p`** (Core `eq:shift-domain`): on the bonds
in the set `Z` the field is at most `L^p m`; at the plaquettes in `Z` its differences are at most
`m`, and so are their Hölder quotients, in the distance in units of `L^p`, for distances of at most
`L^p`. All is in the units of the fine lattice. -/
structure HasUnitBounds {E : Type*} [NormedAddCommGroup E] (S : Scales) (p : ℕ) (β : ℝ)
    (Z : Finset (Site S.size)) (B : Fin 4 × Site S.size → E) (m : ℝ) : Prop where
  norm_le : ∀ μ, ∀ x ∈ Z, ‖B (μ, x)‖ ≤ (S.L : ℝ) ^ p * m
  norm_sub_le : ∀ ν μ, ∀ x ∈ Z, x + unit _ ν ∈ Z → ‖B (μ, x + unit _ ν) - B (μ, x)‖ ≤ m
  norm_sub_sub_le : ∀ ν μ, ∀ x ∈ Z, ∀ x' ∈ Z, x + unit _ ν ∈ Z → x' + unit _ ν ∈ Z →
    d1 x x' ≤ S.L ^ p →
      ‖(B (μ, x' + unit _ ν) - B (μ, x')) - (B (μ, x + unit _ ν) - B (μ, x))‖ ≤
        m * ((d1 x x' : ℝ) / (S.L : ℝ) ^ p) ^ β

namespace HasUnitBounds

variable {E : Type*} [NormedAddCommGroup E] {p : ℕ} {β : ℝ}
  {Z : Finset (Site S.size)} {B B' : Fin 4 × Site S.size → E} {m m' : ℝ}

/-- The bounds hold with a larger number. -/
theorem mono (h : HasUnitBounds S p β Z B m) (hm : m ≤ m') : HasUnitBounds S p β Z B m' where
  norm_le μ x hx := (h.norm_le μ x hx).trans (by gcongr)
  norm_sub_le ν μ x hx hx₁ := (h.norm_sub_le ν μ x hx hx₁).trans hm
  norm_sub_sub_le ν μ x hx x' hx' h₁ h₂ hd := (h.norm_sub_sub_le ν μ x hx x' hx' h₁ h₂ hd).trans
    (by gcongr)

/-- The bounds see the field on `Z` only. -/
theorem congr (h : HasUnitBounds S p β Z B m) (hB : ∀ μ, ∀ x ∈ Z, B' (μ, x) = B (μ, x)) :
    HasUnitBounds S p β Z B' m where
  norm_le μ x hx := by rw [hB μ x hx]; exact h.norm_le μ x hx
  norm_sub_le ν μ x hx hx₁ := by rw [hB μ x hx, hB μ _ hx₁]; exact h.norm_sub_le ν μ x hx hx₁
  norm_sub_sub_le ν μ x hx x' hx' h₁ h₂ hd := by
    rw [hB μ x hx, hB μ _ hx', hB μ _ h₁, hB μ _ h₂]
    exact h.norm_sub_sub_le ν μ x hx x' hx' h₁ h₂ hd

/-- The bounds of a difference add up. -/
theorem sub (h : HasUnitBounds S p β Z B m) (h' : HasUnitBounds S p β Z B' m') :
    HasUnitBounds S p β Z (B - B') (m + m') where
  norm_le μ x hx := by
    rw [mul_add]
    exact (_root_.norm_sub_le _ _).trans (add_le_add (h.norm_le μ x hx) (h'.norm_le μ x hx))
  norm_sub_le ν μ x hx hx₁ := by
    rw [Pi.sub_apply, Pi.sub_apply, sub_sub_sub_comm]
    exact (_root_.norm_sub_le _ _).trans
      (add_le_add (h.norm_sub_le ν μ x hx hx₁) (h'.norm_sub_le ν μ x hx hx₁))
  norm_sub_sub_le ν μ x hx x' hx' h₁ h₂ hd := by
    simp only [Pi.sub_apply]
    rw [sub_sub_sub_comm (B (μ, x' + _)), sub_sub_sub_comm (B (μ, x + _)), sub_sub_sub_comm,
      add_mul]
    exact (_root_.norm_sub_le _ _).trans (add_le_add (h.norm_sub_sub_le ν μ x hx x' hx' h₁ h₂ hd)
      (h'.norm_sub_sub_le ν μ x hx x' hx' h₁ h₂ hd))

/-- The bounds of `-B` are those of `B`. -/
theorem neg (h : HasUnitBounds S p β Z B m) : HasUnitBounds S p β Z (-B) m where
  norm_le μ x hx := by rw [Pi.neg_apply, norm_neg]; exact h.norm_le μ x hx
  norm_sub_le ν μ x hx hx₁ := by
    rw [Pi.neg_apply, Pi.neg_apply, neg_sub_neg, norm_sub_rev]
    exact h.norm_sub_le ν μ x hx hx₁
  norm_sub_sub_le ν μ x hx x' hx' h₁ h₂ hd := by
    refine (h.norm_sub_sub_le ν μ x hx x' hx' h₁ h₂ hd).trans_eq' ?_
    rw [← norm_neg]
    simp only [Pi.neg_apply]
    congr 1
    abel

/-- **The bounds on a set from those in a weight**: if the bounds hold with the weight `ω` and the
number `K t`, and `t ≤ θ ω` on `Z`, they hold on `Z` with `K θ`. -/
theorem of_weight {K t θ : ℝ} (hK : 0 ≤ K) {Y : Fin 4 × Site S.size → E}
    {Z : Finset (Site S.size)} {ω : Site S.size → ℝ} (hω : ∀ x, 0 < ω x)
    (hZ : ∀ x ∈ Z, t ≤ θ * ω x)
    (h₀ : ∀ μ x, ω x * ‖Y (μ, x)‖ ≤ (S.L : ℝ) ^ p * K * t)
    (h₁ : ∀ ν μ x, ω x * ‖Y (μ, x + unit _ ν) - Y (μ, x)‖ ≤ K * t)
    (h₂ : ∀ (ν μ : Fin 4) (x x' : Site S.size), d1 x x' ≤ S.L ^ p →
      ω x * ‖(Y (μ, x' + unit _ ν) - Y (μ, x')) - (Y (μ, x + unit _ ν) - Y (μ, x))‖ ≤
        ((d1 x x' : ℝ) / (S.L : ℝ) ^ p) ^ β * K * t) :
    HasUnitBounds S p β Z Y (K * θ) := by
  have key {x} (hx : x ∈ Z) {a b : ℝ} (hb : 0 ≤ b) (h : ω x * a ≤ b * t) : a ≤ b * θ := by
    refine le_of_mul_le_mul_left (h.trans ?_) (hω x)
    rw [show ω x * (b * θ) = b * (θ * ω x) by ring]
    exact mul_le_mul_of_nonneg_left (hZ x hx) hb
  refine ⟨fun μ x hx ↦ ?_, fun ν μ x hx _ ↦ ?_, fun ν μ x hx x' _ _ _ hd ↦ ?_⟩
  · exact (key hx (by positivity) (h₀ μ x)).trans_eq (by ring)
  · exact key hx hK (h₁ ν μ x)
  · exact (key hx (by positivity) (h₂ ν μ x x' hd)).trans_eq (by ring)

end HasUnitBounds

/-! ### The numbers of upstream -/

variable {N : ℕ} {G : GaugeGroup N} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R]
  (D : DomainSeq S e he R)

/-- **A field with values in `𝔤` as a field of upstream with values in `𝔤^c`**: the transport of the
sites, and the inclusion `𝔤 ⊂ 𝔤^c`. -/
def DomainSeq.lieLift (hG : G.LieInput) : (Fin 4 × Site S.size → LieSpace hG) →ₗ[ℝ]
    (Fin 4 → Site (SequenceAverages.N0 D.toSeqDom) → G.lieCSubmodule hG) where
  toFun B μ x := LieSpace.toLieC hG (B (μ, x.cast D.size_eq_N0.symm))
  map_add' B B' := by ext; simp
  map_smul' t B := by ext; simp

/-- The value of `lieLift`. -/
theorem DomainSeq.lieLift_apply (hG : G.LieInput) (B : Fin 4 × Site S.size → LieSpace hG)
    (μ : Fin 4) (x : Site (SequenceAverages.N0 D.toSeqDom)) :
    D.lieLift hG B μ x = LieSpace.toLieC hG (B (μ, x.cast D.size_eq_N0.symm)) := rfl

/-- **The numbers of `eq:shift-domain` from the bounds in lattice units**: on the domain of the
sites `Z` the number `‖·‖_X` at the scale `j` is at most `√N a_j L^j m`. -/
theorem DomainSeq.xNorm_lieLift_le {hG : G.LieInput} {Z : Finset (Site S.size)} {j : ℕ}
    (hj : 2 * (S.L ^ j + 2) < S.size) {β m : ℝ} (hm : 0 ≤ m)
    {B : Fin 4 × Site S.size → LieSpace hG} (hB : HasUnitBounds S j β Z B m) :
    xNorm (S := D.toSeqDom) hG (S.toTorus Z) j β (D.lieLift hG B) ≤
      √N * (S.spacing j * (S.L : ℝ) ^ j * m) := by
  obtain ⟨h₀, h₁, h₂⟩ := hB
  have hs := S.spacing_pos j
  have hs₀ := S.spacing_pos 0
  have hL : (0 : ℝ) < (S.L : ℝ) ^ j := pow_pos (Nat.cast_pos.2 S.L_pos) _
  have hsL : S.spacing j = S.spacing 0 * (S.L : ℝ) ^ j := by
    have := S.spacing_div_spacing j 0
    rw [div_eq_iff hs₀.ne'] at this
    rw [this]; simp [mul_comm]
  have haC : aC D.toSeqDom = (S.spacing 0 : ℂ) := by rw [aC, D.a0_toSeqDom]
  have hγ : 0 ≤ √N * (S.spacing j * (S.L : ℝ) ^ j * m) := by positivity
  have hZ (x : Site (SequenceAverages.N0 D.toSeqDom)) : x ∈ fineSet D.toSeqDom (S.toTorus Z) ↔
      x.cast D.size_eq_N0.symm ∈ Z := by
    change x ∈ D.toSeqDom.ef ⁻¹' S.toTorus Z ↔ _
    rw [D.ef_preimage_toTorus, Site.mem_image_cast, Finset.mem_coe]
  have hu (x : Site (SequenceAverages.N0 D.toSeqDom)) (ν : Fin 4) :
      (x + unit _ ν).cast D.size_eq_N0.symm = x.cast D.size_eq_N0.symm + unit _ ν :=
    Site.cast_add_unit _ x ν
  have hv (X : LieSpace hG) := X.norm_val_le
  have hg (ν μ x) : gradL D.toSeqDom (ν, μ) x (liftFormL hG (D.lieLift hG B)) =
      (S.spacing 0 : ℂ)⁻¹ • LieSpace.val (B (μ, x.cast D.size_eq_N0.symm + unit _ ν) -
        B (μ, x.cast D.size_eq_N0.symm)) := by
    rw [← hu, map_sub, ← haC]
    rfl
  have ho (ν μ : Fin 4) {o : Fin 4 → ℤ} (ho : o ∈ squareOffsets ν μ) (κ) : 0 ≤ o κ ∧ o κ ≤ 2 := by
    simp only [squareOffsets, Finset.mem_insert, Finset.mem_singleton] at ho
    rcases ho with rfl | rfl | rfl | rfl <;>
      simp only [Pi.zero_apply, Pi.add_apply, Pi.single_apply] <;> (try split_ifs) <;> omega
  have ho₀ (x : Site (SequenceAverages.N0 D.toSeqDom)) : offSite D.toSeqDom x 0 = x := by
    funext κ; simp [offSite]
  have ho₁ (x : Site (SequenceAverages.N0 D.toSeqDom)) (ν : Fin 4) :
      offSite D.toSeqDom x (Pi.single ν 1) = x + unit _ ν := by
    funext κ
    by_cases h : κ = ν
    · subst h; simp [offSite, unit]
    · simp [offSite, unit, h]
  refine (xNorm_isSupOf (S := D.toSeqDom) hG _ j β).2 _ _ hγ ?_
  rintro (⟨⟨μ, x⟩, hx⟩ | ⟨⟨ν, μ, x⟩, hx⟩ | ⟨⟨⟨ν, μ⟩, x, x', γ⟩, hx, hne, hd, -⟩)
  · have h := (hv _).trans (mul_le_mul_of_nonneg_left (h₀ μ _ ((hZ x).1 hx.1)) (Real.sqrt_nonneg _))
    simp only [xNormL, Sum.elim_inl, ContinuousLinearMap.comp_apply, smul_apply, norm_smul,
      Complex.norm_real, D.sp_toSeqDom, Real.norm_of_nonneg hs.le]
    refine (mul_le_mul_of_nonneg_left h hs.le).trans_eq (by ring)
  · have h := (hv _).trans (mul_le_mul_of_nonneg_left (h₁ ν μ _ ((hZ x).1 hx.1)
      ((hu x ν).symm ▸ (hZ _).1 hx.2.1)) (Real.sqrt_nonneg _))
    simp only [xNormL, Sum.elim_inl, Sum.elim_inr, ContinuousLinearMap.comp_apply, smul_apply, hg,
      norm_smul, Complex.norm_real, D.sp_toSeqDom, norm_inv, Real.norm_of_nonneg hs₀.le,
      Real.norm_of_nonneg (sq_nonneg (S.spacing j))]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (inv_pos.2 hs₀).le)
      (sq_nonneg _)).trans_eq ?_
    rw [hsL]
    field_simp
  · have hN : SequenceAverages.N0 D.toSeqDom = S.size := D.size_eq_N0.symm
    have hdd : d1 x x' ≤ S.L ^ j := hd
    have hm₀ : (0 : Fin 4 → ℤ) ∈ squareOffsets ν μ := by simp [squareOffsets]
    have hm₁ : (Pi.single ν 1 : Fin 4 → ℤ) ∈ squareOffsets ν μ := by simp [squareOffsets]
    have hl {o} (h : o ∈ squareOffsets ν μ) := (hZ _).1 (hx (corner_mem_pairBox_left D.toSeqDom
      (squareOffsets_nonempty ν μ) h (ho ν μ h) (by omega) x x'))
    have hr {o} (h : o ∈ squareOffsets ν μ) := (hZ _).1 (hx (corner_mem_pairBox_right D.toSeqDom
      (squareOffsets_nonempty ν μ) h (ho ν μ h) x x' (by omega)))
    have h := (hv _).trans (mul_le_mul_of_nonneg_left (h₂ ν μ _ (ho₀ x ▸ hl hm₀) _ (ho₀ x' ▸ hr hm₀)
      (hu x ν ▸ ho₁ x ν ▸ hl hm₁) (hu x' ν ▸ ho₁ x' ν ▸ hr hm₁)
      ((d1_cast _ x x').trans_le hdd)) (Real.sqrt_nonneg _))
    rw [d1_cast] at h
    have hw : 0 < (d1 x x' : ℝ) / (S.L : ℝ) ^ j :=
      div_pos (Nat.cast_pos.2 (Transports.d1_pos hne)) hL
    simp only [xNormL, Sum.elim_inr, ContinuousLinearMap.comp_apply, smul_apply, sub_apply, hg,
      norm_smul, Complex.norm_real, holderWeight, D.sp_toSeqDom, ← smul_sub, ← map_sub, norm_inv,
      Real.norm_of_nonneg hs₀.le]
    rw [Real.norm_of_nonneg (by positivity)]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (inv_pos.2 hs₀).le)
      (by positivity)).trans_eq ?_
    change S.spacing j ^ 2 * ((d1 x x' : ℝ) / (S.L : ℝ) ^ j) ^ (-β) * _ = _
    rw [Real.rpow_neg hw.le, hsL]
    have := (Real.rpow_pos_of_pos hw β).ne'
    field_simp

end CoreLean.WilsonLoop
