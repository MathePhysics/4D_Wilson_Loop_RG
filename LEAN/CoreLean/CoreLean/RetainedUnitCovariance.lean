module

public import CoreLean.RetainedUnitForm
public import CoreLean.GaussDensity

@[expose] public section

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages MultiscaleAverages RetainedGauge
open scoped Matrix.Norms.L2Operator Matrix

variable {N : ℕ}

/-! ### `def:unit-form`(iii): the covariance of the unit lattice -/

/-- The symmetric bilinear part of the second order of `C̃(·)(c)`: `C̃^{(2)}(B, B') = ½D²C̃(0)[B, B']`. -/
def Ct2bil {n : ℕ} [NeZero n] (V : Config N n) (B B' : Form1 N n) (y : Site n) (μ : Fin 4) (h : ℕ) :
    Matrix (Fin N) (Fin N) ℂ :=
  (2 : ℂ)⁻¹ • fderiv ℂ (fderiv ℂ (fun B'' => Ct V B'' y μ h)) 0 B B'

open Classical in
/-- The bilinear form of `𝐆^{(2)}`. -/
def G2bil (S : SeqDom) (n : ℕ) (V : Config N (nn (hS S) S.mT S.k n)) (B B' : Form1 N (nn (hS S) S.mT S.k n)) : ℂ :=
  ∑ y ∈ Finset.univ.filter (fun y : Site (nn (hS S) S.mT S.k (n + 1)) => levelPoint S (n + 1) y ∈ S.Γ (n + 1)),
    ∑ x ∈ Finset.univ.filter (fun x : BlockPaths.Pts (hS S) => BlockPaths.offP (hS S) x ≠ 0),
      ntr (Btil V (up (hS S) S.mT S.k n y) (hS S) x B * Btil V (up (hS S) S.mT S.k n y) (hS S) x B')

variable [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)

/-- **The bilinear form of the unit lattice**, `(B, B') ↦ ⟨B, Δ^{(n)}B'⟩`, with `⟨B, Δ^{(n)}B⟩ = unitForm`. -/
def unitBil (S : SeqDom) (n : ℕ) (ΩD : Set (Tor (ellT S.L S.mT))) (U : Config N (SequenceAverages.N0 (oldSeq S n)))
    (J : Form1 N (SequenceAverages.N0 (oldSeq S n))) {rM : ℝ}
    (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n) (B B' : Form1 N (nn (hS S) S.mT S.k n)) : ℂ :=
  SequenceIndex.pairLB (oldSeq S n) N (embB S n B) (firstOp hG S n ΩD U J (embB S n B')) -
    2 * ConcretePairing.pairForm1 (PairConcrete.aC (oldSeq S n))
      (WalkLocal.dirichletH1 (S := oldSeq S n) hG ΩD U J
        (embB S n (σ.hmap fun c => Ct2bil σ.Vref B B' (cm (hS S) S.mT S.k n c) c.1 (hS S)))) J +
    G2bil S n σ.Vref B B'

lemma unitBil_self (S : SeqDom) (n : ℕ) (ΩD : Set (Tor (ellT S.L S.mT)))
    (U : Config N (SequenceAverages.N0 (oldSeq S n))) (J : Form1 N (SequenceAverages.N0 (oldSeq S n))) {rM : ℝ}
    (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n) (B : Form1 N (nn (hS S) S.mT S.k n)) :
    unitBil hG S n ΩD U J σ B B = unitForm hG S n ΩD U J σ B := rfl

omit [NeZero N] in
lemma embB_add (S : SeqDom) (n : ℕ) (B B' : Form1 N (nn (hS S) S.mT S.k n)) :
    embB S n (B + B') = embB S n B + embB S n B' := by
  classical
  funext c; simp only [embB, Pi.add_apply]; split_ifs <;> simp [smul_add]

omit [NeZero N] in
lemma embB_smul (S : SeqDom) (n : ℕ) (a : ℂ) (B : Form1 N (nn (hS S) S.mT S.k n)) :
    embB S n (a • B) = a • embB S n B := by
  classical
  funext c; simp only [embB, Pi.smul_apply]; split_ifs <;> simp [smul_comm a]

omit [NeZero N] in
lemma hmap_add {h m k j : ℕ} {rM : ℝ} (σ : CoordSetting G (r0 h rM) h m k j)
    (D D' : Fin 4 × CoarseL h m k j → Matrix (Fin N) (Fin N) ℂ) :
    σ.hmap (D + D') = σ.hmap D + σ.hmap D' := by
  simp only [CoordSetting.hmap, Pi.add_apply, map_add, Finset.sum_add_distrib]

omit [NeZero N] in
lemma hmap_smul {h m k j : ℕ} {rM : ℝ} (σ : CoordSetting G (r0 h rM) h m k j) (a : ℂ)
    (D : Fin 4 × CoarseL h m k j → Matrix (Fin N) (Fin N) ℂ) : σ.hmap (a • D) = a • σ.hmap D := by
  simp only [CoordSetting.hmap, Pi.smul_apply, map_smul, Finset.smul_sum]

omit [NeZero N] in
lemma G2bil_add_left (S : SeqDom) (n : ℕ) (V : Config N (nn (hS S) S.mT S.k n)) (B₁ B₂ B' : Form1 N (nn (hS S) S.mT S.k n)) :
    G2bil S n V (B₁ + B₂) B' = G2bil S n V B₁ B' + G2bil S n V B₂ B' := by
  simp only [G2bil, map_add, Matrix.add_mul, ntr_add', Finset.sum_add_distrib]

omit [NeZero N] in
lemma G2bil_add_right (S : SeqDom) (n : ℕ) (V : Config N (nn (hS S) S.mT S.k n)) (B B₁ B₂ : Form1 N (nn (hS S) S.mT S.k n)) :
    G2bil S n V B (B₁ + B₂) = G2bil S n V B B₁ + G2bil S n V B B₂ := by
  simp only [G2bil, map_add, Matrix.mul_add, ntr_add', Finset.sum_add_distrib]

omit [NeZero N] in
lemma G2bil_smul_left (S : SeqDom) (n : ℕ) (V : Config N (nn (hS S) S.mT S.k n)) (a : ℂ) (B B' : Form1 N (nn (hS S) S.mT S.k n)) :
    G2bil S n V (a • B) B' = a * G2bil S n V B B' := by
  simp only [G2bil, map_smul, Matrix.smul_mul, ntr_smul, Finset.mul_sum]

omit [NeZero N] in
lemma G2bil_smul_right (S : SeqDom) (n : ℕ) (V : Config N (nn (hS S) S.mT S.k n)) (a : ℂ) (B B' : Form1 N (nn (hS S) S.mT S.k n)) :
    G2bil S n V B (a • B') = a * G2bil S n V B B' := by
  simp only [G2bil, map_smul, Matrix.mul_smul, ntr_smul, Finset.mul_sum]

omit [NeZero N] in
lemma Ct2bil_add_left {n : ℕ} [NeZero n] (V : Config N n) (B₁ B₂ B' : Form1 N n) (y : Site n) (μ : Fin 4) (h : ℕ) :
    Ct2bil V (B₁ + B₂) B' y μ h = Ct2bil V B₁ B' y μ h + Ct2bil V B₂ B' y μ h := by
  simp only [Ct2bil, map_add, ContinuousLinearMap.add_apply, smul_add]

omit [NeZero N] in
lemma Ct2bil_add_right {n : ℕ} [NeZero n] (V : Config N n) (B B₁ B₂ : Form1 N n) (y : Site n) (μ : Fin 4) (h : ℕ) :
    Ct2bil V B (B₁ + B₂) y μ h = Ct2bil V B B₁ y μ h + Ct2bil V B B₂ y μ h := by
  simp only [Ct2bil, map_add, smul_add]

omit [NeZero N] in
lemma Ct2bil_smul_left {n : ℕ} [NeZero n] (V : Config N n) (a : ℂ) (B B' : Form1 N n) (y : Site n) (μ : Fin 4)
    (h : ℕ) : Ct2bil V (a • B) B' y μ h = a • Ct2bil V B B' y μ h := by
  simp only [Ct2bil, map_smul, ContinuousLinearMap.smul_apply, smul_comm a]

omit [NeZero N] in
lemma Ct2bil_smul_right {n : ℕ} [NeZero n] (V : Config N n) (a : ℂ) (B B' : Form1 N n) (y : Site n) (μ : Fin 4)
    (h : ℕ) : Ct2bil V B (a • B') y μ h = a • Ct2bil V B B' y μ h := by
  simp only [Ct2bil, map_smul, smul_comm a]

/-- **The form of the unit lattice is a bilinear form.** -/
def unitBilL (S : SeqDom) (n : ℕ) (ΩD : Set (Tor (ellT S.L S.mT))) (U : Config N (SequenceAverages.N0 (oldSeq S n)))
    (J : Form1 N (SequenceAverages.N0 (oldSeq S n))) {rM : ℝ}
    (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n) :
    Form1 N (nn (hS S) S.mT S.k n) →ₗ[ℂ] Form1 N (nn (hS S) S.mT S.k n) →ₗ[ℂ] ℂ :=
  LinearMap.mk₂ ℂ (unitBil hG S n ΩD U J σ)
    (fun B₁ B₂ B' => by
      have e : (fun c => Ct2bil σ.Vref (B₁ + B₂) B' (cm (hS S) S.mT S.k n c) c.1 (hS S)) =
          (fun c => Ct2bil σ.Vref B₁ B' (cm (hS S) S.mT S.k n c) c.1 (hS S)) +
            fun c => Ct2bil σ.Vref B₂ B' (cm (hS S) S.mT S.k n c) c.1 (hS S) :=
        funext fun c => Ct2bil_add_left _ _ _ _ _ _ _
      simp only [unitBil, e, hmap_add, embB_add, map_add, LinearMap.add_apply, G2bil_add_left]
      ring)
    (fun a B B' => by
      have e : (fun c => Ct2bil σ.Vref (a • B) B' (cm (hS S) S.mT S.k n c) c.1 (hS S)) =
          a • fun c => Ct2bil σ.Vref B B' (cm (hS S) S.mT S.k n c) c.1 (hS S) :=
        funext fun c => Ct2bil_smul_left _ _ _ _ _ _ _
      simp only [unitBil, e, hmap_smul, embB_smul, map_smul, LinearMap.smul_apply, G2bil_smul_left, smul_eq_mul]
      ring)
    (fun B B₁ B₂ => by
      have e : (fun c => Ct2bil σ.Vref B (B₁ + B₂) (cm (hS S) S.mT S.k n c) c.1 (hS S)) =
          (fun c => Ct2bil σ.Vref B B₁ (cm (hS S) S.mT S.k n c) c.1 (hS S)) +
            fun c => Ct2bil σ.Vref B B₂ (cm (hS S) S.mT S.k n c) c.1 (hS S) :=
        funext fun c => Ct2bil_add_right _ _ _ _ _ _ _
      simp only [unitBil, e, hmap_add, embB_add, map_add, LinearMap.add_apply, G2bil_add_right]
      ring)
    (fun a B B' => by
      have e : (fun c => Ct2bil σ.Vref B (a • B') (cm (hS S) S.mT S.k n c) c.1 (hS S)) =
          a • fun c => Ct2bil σ.Vref B B' (cm (hS S) S.mT S.k n c) c.1 (hS S) :=
        funext fun c => Ct2bil_smul_right _ _ _ _ _ _ _
      simp only [unitBil, e, hmap_smul, embB_smul, map_smul, LinearMap.smul_apply, G2bil_smul_right, smul_eq_mul]
      ring)

omit [NeZero N] in
lemma restrictStar_add {h m k j : ℕ} {rM : ℝ} (σ : CoordSetting G (r0 h rM) h m k j) (B B' : Form1 N (nn h m k j)) :
    σ.restrictStar (B + B') = σ.restrictStar B + σ.restrictStar B' := by
  classical
  funext ν z; simp only [CoordSetting.restrictStar, Pi.add_apply]; split_ifs <;> simp

omit [NeZero N] in
lemma restrictStar_smul {h m k j : ℕ} {rM : ℝ} (σ : CoordSetting G (r0 h rM) h m k j) (a : ℂ)
    (B : Form1 N (nn h m k j)) : σ.restrictStar (a • B) = a • σ.restrictStar B := by
  classical
  funext ν z; simp only [CoordSetting.restrictStar, Pi.smul_apply]; split_ifs <;> simp

omit [NeZero N] in
/-- `C` of `def:unit-average`(iii) is linear. -/
def CmapL {h m k j : ℕ} {rM : ℝ} (σ : CoordSetting G (r0 h rM) h m k j) :
    Form1 N (nn h m k j) →ₗ[ℂ] Form1 N (nn h m k j) where
  toFun := σ.Cmap
  map_add' B B' := by
    have e : (fun c => ((2 * h + 1 : ℕ) : ℂ) • σ.Qt (σ.restrictStar (B + B')) c) =
        (fun c => ((2 * h + 1 : ℕ) : ℂ) • σ.Qt (σ.restrictStar B) c) +
          fun c => ((2 * h + 1 : ℕ) : ℂ) • σ.Qt (σ.restrictStar B') c := by
      funext c; simp only [CoordSetting.Qt, restrictStar_add, map_add, smul_add, Pi.add_apply]
    show σ.Cmap (B + B') = σ.Cmap B + σ.Cmap B'
    unfold CoordSetting.Cmap
    rw [e, hmap_add, restrictStar_add]; abel
  map_smul' a B := by
    have e : (fun c => ((2 * h + 1 : ℕ) : ℂ) • σ.Qt (σ.restrictStar (a • B)) c) =
        a • fun c => ((2 * h + 1 : ℕ) : ℂ) • σ.Qt (σ.restrictStar B) c := by
      funext c; simp only [CoordSetting.Qt, restrictStar_smul, map_smul, Pi.smul_apply, smul_comm a]
    show σ.Cmap (a • B) = a • σ.Cmap B
    unfold CoordSetting.Cmap
    rw [e, hmap_smul, restrictStar_smul, smul_sub]

open Classical in
/-- **`𝖻^*(Λ) = 𝖻^*(𝒪) ∩ Λ^{(n)}_b`**: the bonds of `𝖻'^*` with both ends in `Λ`. -/
def bStarL (S : SeqDom) (n : ℕ) {rM : ℝ} (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n)
    (Λ : Set (Tor (ellT S.L S.mT))) : Finset (Fin 4 × Site (nn (hS S) S.mT S.k n)) :=
  Finset.univ.filter fun b => b ∈ σ.bStar ∧ levelPoint S n b.2 ∈ Λ ∧ levelPoint S n (b.2 + unit _ b.1) ∈ Λ

/-- The coordinates of the functions on `𝖻^*(Λ)` with values in `𝔤`: a bond and an element of the orthonormal basis
of `𝔤` for `tr XY`. -/
abbrev Idx (S : SeqDom) (n : ℕ) {rM : ℝ} (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n)
    (Λ : Set (Tor (ellT S.L S.mT))) :=
  {b // b ∈ bStarL S n σ Λ} × Fin (Module.finrank ℝ (HS hG))

/-- The field of a coordinate: `δ_b(e_a)`. -/
def fld (S : SeqDom) (n : ℕ) {rM : ℝ} (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n)
    (Λ : Set (Tor (ellT S.L S.mT))) (i : Idx hG S n σ Λ) : Form1 N (nn (hS S) S.mT S.k n) :=
  deltaB i.1.1 ((hsBasis hG i.2 : ↥(lieSub hG)) : Matrix (Fin N) (Fin N) ℂ)

/-- The function `B̃(x) = Σ_i x_i δ_{b_i}(e_{a_i})` of the coordinates `x`. -/
def Bfld (S : SeqDom) (n : ℕ) {rM : ℝ} (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n)
    (Λ : Set (Tor (ellT S.L S.mT))) (x : Idx hG S n σ Λ → ℝ) : Form1 N (nn (hS S) S.mT S.k n) :=
  ∑ i, ((x i : ℝ) : ℂ) • fld hG S n σ Λ i

/-- The function `B̃(z) = Σ_i z_i δ_{b_i}(e_{a_i})` of complex coordinates `z`: the complex-linear extension of the
functions on `𝖻^*(Λ)` with values in `𝔤` to those with values in `𝔤^c`. -/
def BfldC (S : SeqDom) (n : ℕ) {rM : ℝ} (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n)
    (Λ : Set (Tor (ellT S.L S.mT))) (z : Idx hG S n σ Λ → ℂ) : Form1 N (nn (hS S) S.mT S.k n) :=
  ∑ i, z i • fld hG S n σ Λ i

lemma Bfld_eq_BfldC (S : SeqDom) (n : ℕ) {rM : ℝ} (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n)
    (Λ : Set (Tor (ellT S.L S.mT))) (x : Idx hG S n σ Λ → ℝ) :
    Bfld hG S n σ Λ x = BfldC hG S n σ Λ (fun i => (x i : ℂ)) := rfl

/-- **The matrix of the form `B̃ ↦ ⟨CB̃, Δ^{(n)}CB̃⟩`** on the functions on `𝖻^*(Λ)`, in the coordinates of the
orthonormal basis of `𝔤`: the symmetrised complex matrix, so that it is holomorphic in the pair. -/
def GamC (S : SeqDom) (n : ℕ) (ΩD : Set (Tor (ellT S.L S.mT))) (U : Config N (SequenceAverages.N0 (oldSeq S n)))
    (J : Form1 N (SequenceAverages.N0 (oldSeq S n))) {rM : ℝ}
    (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n) (Λ : Set (Tor (ellT S.L S.mT))) :
    Matrix (Idx hG S n σ Λ) (Idx hG S n σ Λ) ℂ := fun i j =>
  (unitBil hG S n ΩD U J σ (σ.Cmap (fld hG S n σ Λ i)) (σ.Cmap (fld hG S n σ Λ j)) +
    unitBil hG S n ΩD U J σ (σ.Cmap (fld hG S n σ Λ j)) (σ.Cmap (fld hG S n σ Λ i))) / 2

lemma GamC_symm (S : SeqDom) (n : ℕ) (ΩD : Set (Tor (ellT S.L S.mT)))
    (U : Config N (SequenceAverages.N0 (oldSeq S n))) (J : Form1 N (SequenceAverages.N0 (oldSeq S n))) {rM : ℝ}
    (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n) (Λ : Set (Tor (ellT S.L S.mT))) (i j : Idx hG S n σ Λ) :
    GamC hG S n ΩD U J σ Λ i j = GamC hG S n ΩD U J σ Λ j i := by
  simp only [GamC, add_comm]

/-- **`Σ z_i z_j Γ_{ij} = ⟨CB̃(z), Δ^{(n)}CB̃(z)⟩`**: `GamC` is the matrix of the form of `def:unit-form`(iii), for
complex coordinates. -/
theorem GamC_quad (S : SeqDom) (n : ℕ) (ΩD : Set (Tor (ellT S.L S.mT)))
    (U : Config N (SequenceAverages.N0 (oldSeq S n))) (J : Form1 N (SequenceAverages.N0 (oldSeq S n))) {rM : ℝ}
    (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n) (Λ : Set (Tor (ellT S.L S.mT)))
    (z : Idx hG S n σ Λ → ℂ) :
    ∑ i, ∑ j, z i * GamC hG S n ΩD U J σ Λ i j * z j =
      unitForm hG S n ΩD U J σ (σ.Cmap (BfldC hG S n σ Λ z)) := by
  set β := unitBilL hG S n ΩD U J σ with hβ
  set f := fun i => σ.Cmap (fld hG S n σ Λ i) with hf
  have hC : σ.Cmap (BfldC hG S n σ Λ z) = ∑ i, z i • f i := by
    change CmapL σ (BfldC hG S n σ Λ z) = _
    simp only [BfldC, map_sum, map_smul]; rfl
  have hexp : unitForm hG S n ΩD U J σ (σ.Cmap (BfldC hG S n σ Λ z)) =
      ∑ i, ∑ j, z i * z j * unitBil hG S n ΩD U J σ (f j) (f i) := by
    rw [← unitBil_self, hC]
    change β (∑ i, z i • f i) (∑ j, z j • f j) = _
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [hβ, unitBilL, LinearMap.mk₂_apply]; ring
  rw [hexp]
  have hsw : ∑ i, ∑ j, z i * z j * unitBil hG S n ΩD U J σ (f j) (f i) =
      ∑ i, ∑ j, z i * z j * unitBil hG S n ΩD U J σ (f i) (f j) := by
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_; ring
  calc ∑ i, ∑ j, z i * GamC hG S n ΩD U J σ Λ i j * z j
      = (∑ i, ∑ j, z i * z j * unitBil hG S n ΩD U J σ (f i) (f j) +
          ∑ i, ∑ j, z i * z j * unitBil hG S n ΩD U J σ (f j) (f i)) / 2 := by
        rw [← Finset.sum_add_distrib, Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_add_distrib, Finset.sum_div]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [GamC, hf]; ring
    _ = _ := by rw [← hsw]; ring

/-- **`def:unit-form`(iii), the covariance of the unit lattice** in `Λ`: `C^{(n)}(Λ)`, the inverse of the matrix of the
form, holomorphic in the pair where the matrix is invertible; at a real pair where the form is positive definite it
is the covariance of the Gaussian measure `gaussU`. -/
def covU (S : SeqDom) (n : ℕ) (ΩD : Set (Tor (ellT S.L S.mT))) (U : Config N (SequenceAverages.N0 (oldSeq S n)))
    (J : Form1 N (SequenceAverages.N0 (oldSeq S n))) {rM : ℝ}
    (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n) (Λ : Set (Tor (ellT S.L S.mT))) :
    Matrix (Idx hG S n σ Λ) (Idx hG S n σ Λ) ℂ :=
  (GamC hG S n ΩD U J σ Λ)⁻¹

/-- The real part of the matrix of the form; at a real pair it is the matrix itself (`GamC_real`). -/
def GamR (S : SeqDom) (n : ℕ) (ΩD : Set (Tor (ellT S.L S.mT))) (U : Config N (SequenceAverages.N0 (oldSeq S n)))
    (J : Form1 N (SequenceAverages.N0 (oldSeq S n))) {rM : ℝ}
    (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n) (Λ : Set (Tor (ellT S.L S.mT))) :
    Matrix (Idx hG S n σ Λ) (Idx hG S n σ Λ) ℝ :=
  (GamC hG S n ΩD U J σ Λ).map Complex.re

/-- **`⟨x, Γ_R x⟩ = re⟨CB̃(x), Δ^{(n)}CB̃(x)⟩`** for real coordinates. -/
theorem GamR_quad (S : SeqDom) (n : ℕ) (ΩD : Set (Tor (ellT S.L S.mT)))
    (U : Config N (SequenceAverages.N0 (oldSeq S n))) (J : Form1 N (SequenceAverages.N0 (oldSeq S n))) {rM : ℝ}
    (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n) (Λ : Set (Tor (ellT S.L S.mT)))
    (x : Idx hG S n σ Λ → ℝ) :
    x ⬝ᵥ (GamR hG S n ΩD U J σ Λ *ᵥ x) = (unitForm hG S n ΩD U J σ (σ.Cmap (Bfld hG S n σ Λ x))).re := by
  rw [Bfld_eq_BfldC, ← GamC_quad, Complex.re_sum]
  simp only [dotProduct, Matrix.mulVec, GamR, Matrix.map_apply, Finset.mul_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.re_mul_ofReal, Complex.re_ofReal_mul]
  ring

/-- **`def:unit-form`(iii), the Gaussian measure `μ_{C^{(n)}(Λ)}`**, in the coordinates: the density
`det(Γ/2π)^{1/2}e^{-½⟨x, Γx⟩}` of the real matrix of the form; where it is positive definite this is
`multivariateGaussian 0 Γ⁻¹` (`gaussU_eq`). -/
def gaussU (S : SeqDom) (n : ℕ) (ΩD : Set (Tor (ellT S.L S.mT))) (U : Config N (SequenceAverages.N0 (oldSeq S n)))
    (J : Form1 N (SequenceAverages.N0 (oldSeq S n))) {rM : ℝ}
    (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n) (Λ : Set (Tor (ellT S.L S.mT))) :
    MeasureTheory.Measure (Idx hG S n σ Λ → ℝ) :=
  ComplexGauss.gaussM (GamR hG S n ΩD U J σ Λ)

theorem gaussU_eq (S : SeqDom) (n : ℕ) (ΩD : Set (Tor (ellT S.L S.mT)))
    (U : Config N (SequenceAverages.N0 (oldSeq S n))) (J : Form1 N (SequenceAverages.N0 (oldSeq S n))) {rM : ℝ}
    (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n) (Λ : Set (Tor (ellT S.L S.mT)))
    (hpos : (GamR hG S n ΩD U J σ Λ).PosDef) :
    (gaussU hG S n ΩD U J σ Λ).map (WithLp.toLp 2) =
      ProbabilityTheory.multivariateGaussian 0 (GamR hG S n ΩD U J σ Λ)⁻¹ :=
  ComplexGauss.gaussM_eq hpos

/-- At a pair where the matrix of the form is real, it is the complexification of its real part. -/
theorem GamC_eq_map_GamR (S : SeqDom) (n : ℕ) (ΩD : Set (Tor (ellT S.L S.mT)))
    (U : Config N (SequenceAverages.N0 (oldSeq S n))) (J : Form1 N (SequenceAverages.N0 (oldSeq S n))) {rM : ℝ}
    (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n) (Λ : Set (Tor (ellT S.L S.mT)))
    (hreal : ∀ i j, (GamC hG S n ΩD U J σ Λ i j).im = 0) :
    GamC hG S n ΩD U J σ Λ = (GamR hG S n ΩD U J σ Λ).map Complex.ofReal := by
  ext i j
  apply Complex.ext <;> simp [GamR, hreal i j]

end RetainedUnit
end CoreLean

end
