import CoreLean.RetainedVertexStatement
import CoreLean.RetainedLandauDivergenceCurvature

/-! Fine-lattice locality and the two curvature factors of the vertex. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceOperators PairConcrete Transports
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Scalars" => Form0 N (SequenceAverages.N0 S)

theorem retainedVertexSharp_nonneg {ι : Type*} [Fintype ι] (x : Fine) (v : ι → Fine → Mat) :
    0 ≤ retainedVertexSharp x v := NNReal.coe_nonneg _

set_option maxHeartbeats 2300000 in
theorem retainedVertexSharp_le {ι : Type*} [Fintype ι] (x z : Fine) (i : ι)
    (v : ι → Fine → Mat) (hx : Blocks.dinf x z ≤ 2) : ‖v i z‖ ≤ retainedVertexSharp x v := by
  let s := (Finset.univ : Finset (ι × Fine)).filter (fun t => Blocks.dinf x t.2 ≤ 2)
  let f : (ι × Fine) → NNReal := fun t => ‖v t.1 t.2‖₊
  have hm : (i, z) ∈ s := by
    dsimp only [s]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ (i, z), hx⟩
  have h : f (i, z) ≤ s.sup f := Finset.le_sup (s := s) (f := f) hm
  change ↑(f (i, z)) ≤ (↑(s.sup f) : ℝ)
  exact NNReal.coe_le_coe.mpr h

theorem retainedVertexSharp_le_of_d1 {ι : Type*} [Fintype ι] (x z : Fine) (i : ι)
    (v : ι → Fine → Mat) (hx : Blocks.d1 x z ≤ 2) : ‖v i z‖ ≤ retainedVertexSharp x v :=
  retainedVertexSharp_le x z i v ((Blocks.dinf_le_d1 _ _).trans hx)

theorem retainedVertex_near_self (x : Fine) : Blocks.d1 x x ≤ 2 := by rw [d1_self]; norm_num

theorem retainedVertex_near_add (x : Fine) (i : Fin 4) : Blocks.d1 x (x + unit _ i) ≤ 2 :=
  (d1_add_unit_le x i).trans (by norm_num)

theorem retainedVertex_near_sub (x : Fine) (i : Fin 4) : Blocks.d1 x (x - unit _ i) ≤ 2 :=
  (d1_sub_unit_le x i).trans (by norm_num)

theorem retainedVertex_near_add_add (x : Fine) (i j : Fin 4) :
    Blocks.d1 x (x + unit _ i + unit _ j) ≤ 2 :=
  (d1_triangle x (x + unit _ i) _).trans
    (Nat.add_le_add (d1_add_unit_le x i) (d1_add_unit_le (x + unit _ i) j))

theorem retainedVertex_near_sub_sub (x : Fine) (i j : Fin 4) :
    Blocks.d1 x (x - unit _ i - unit _ j) ≤ 2 :=
  (d1_triangle x (x - unit _ i) _).trans
    (Nat.add_le_add (d1_sub_unit_le x i) (d1_sub_unit_le (x - unit _ i) j))

def retainedVertexPath_self (x : Fine) : RetainedVertexPath x x :=
  ⟨[], trivial, rfl, by simp, (Blocks.dinf_le_d1 _ _).trans (retainedVertex_near_self x)⟩

def retainedVertexPath_fw (x : Fine) (i : Fin 4) : RetainedVertexPath x (x + unit _ i) :=
  ⟨[⟨x, i, true⟩], ⟨rfl, trivial⟩, rfl, by simp,
    (Blocks.dinf_le_d1 _ _).trans (retainedVertex_near_add x i)⟩

def retainedVertexPath_bw (x : Fine) (i : Fin 4) : RetainedVertexPath x (x - unit _ i) :=
  ⟨[⟨x, i, false⟩], ⟨rfl, trivial⟩, rfl, by simp,
    (Blocks.dinf_le_d1 _ _).trans (retainedVertex_near_sub x i)⟩

def retainedVertexPath_fw_fw (x : Fine) (i j : Fin 4) : RetainedVertexPath x (x + unit _ i + unit _ j) :=
  ⟨[⟨x, i, true⟩, ⟨x + unit _ i, j, true⟩], ⟨rfl, rfl, trivial⟩, rfl, by simp,
    (Blocks.dinf_le_d1 _ _).trans (retainedVertex_near_add_add x i j)⟩

def retainedVertexPath_bw_bw (x : Fine) (i j : Fin 4) : RetainedVertexPath x (x - unit _ i - unit _ j) :=
  ⟨[⟨x, i, false⟩, ⟨x - unit _ i, j, false⟩], ⟨rfl, rfl, trivial⟩, rfl, by simp,
    (Blocks.dinf_le_d1 _ _).trans (retainedVertex_near_sub_sub x i j)⟩

def retainedVertexPath_fw_fw_swap (x : Fine) (i j : Fin 4) : RetainedVertexPath x (x + unit _ i + unit _ j) :=
  ⟨[⟨x, j, true⟩, ⟨x + unit _ j, i, true⟩], ⟨rfl, rfl, trivial⟩,
    by change x + unit _ j + unit _ i = _; abel,
    by simp, (Blocks.dinf_le_d1 _ _).trans (retainedVertex_near_add_add x i j)⟩

def retainedVertexPath_bw_bw_swap (x : Fine) (i j : Fin 4) : RetainedVertexPath x (x - unit _ i - unit _ j) :=
  ⟨[⟨x, j, false⟩, ⟨x - unit _ j, i, false⟩], ⟨rfl, rfl, trivial⟩,
    by change x - unit _ j - unit _ i = _; abel,
    by simp, (Blocks.dinf_le_d1 _ _).trans (retainedVertex_near_sub_sub x i j)⟩

@[simp] theorem retainedVertexPath_hol_self (V : Config N (SequenceAverages.N0 S)) (x : Fine) :
    V.hol (retainedVertexPath_self x).bonds = 1 := rfl

@[simp] theorem retainedVertexPath_hol_fw (V : Config N (SequenceAverages.N0 S)) (x : Fine) (i : Fin 4) :
    V.hol (retainedVertexPath_fw x i).bonds = V i x := by simp [Config.hol, retainedVertexPath_fw, Config.val]

@[simp] theorem retainedVertexPath_hol_bw (V : Config N (SequenceAverages.N0 S)) (x : Fine) (i : Fin 4) :
    V.hol (retainedVertexPath_bw x i).bonds = (V i (x - unit _ i))⁻¹ := by
  simp [Config.hol, retainedVertexPath_bw, Config.val]

theorem retainedVertex_aC_norm : ‖aC S‖ = a0 S := by
  change ‖(a0 S : ℂ)‖ = _
  rw [Complex.norm_real, Real.norm_of_nonneg (a0_pos S).le]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6300000 in
-- Two fine transports and one adjoint curvature factor cost at most sixteen.
/-- The two curvature stencils in the weak vertex use the sharp
plaquette bound at the output site. -/
theorem retainedVertex_curvature_bounds (V : Config N (SequenceAverages.N0 S))
    (hPlaquette : ∀ (i j : Fin 4) (x : Fine), ‖(plaq V i j x : Mat) - 1‖ ≤ 1 / 4)
    (hTr : ∀ (i : Fin 4) (x : Fine) (Z : Mat), ‖Ad (V i x) Z‖ ≤ 2 * ‖Z‖ ∧
      ‖Ad (V i x)⁻¹ Z‖ ≤ 2 * ‖Z‖) (f : Scalars) (x : Fine) (i j : Fin 4) :
    let E := (a0 S)⁻¹ ^ 2 *
      retainedVertexSharp x (fun (ij : Fin 4 × Fin 4) z => (plaq V ij.1 ij.2 z : Mat) - 1)
    ‖D1 (aC S) V (D0 (aC S) V f) i j x‖ ≤ (16 * E) * ‖f (x + unit _ i + unit _ j)‖ ∧
      ‖kappaT (aC S) V i j f x‖ ≤ (16 * E) * ‖f (x - unit _ i - unit _ j)‖ := by
  intro E
  let Φ := retainedVertexSharp x (fun (ij : Fin 4 × Fin 4) z => (plaq V ij.1 ij.2 z : Mat) - 1)
  have hΦ : 0 ≤ Φ := retainedVertexSharp_nonneg _ _
  have hForward (z : Fine) (Z : Mat) : ‖Ad (V j z * V i (z + unit _ j)) Z‖ ≤ 4 * ‖Z‖ := by
    rw [Ad_mul]
    exact ((hTr j z _).1.trans
      (mul_le_mul_of_nonneg_left (hTr i (z + unit _ j) Z).1 (by norm_num))).trans_eq (by ring)
  have hBackward (z : Fine) (Z : Mat) : ‖Ad (V j z * V i (z + unit _ j))⁻¹ Z‖ ≤ 4 * ‖Z‖ := by
    rw [_root_.mul_inv_rev, Ad_mul]
    exact ((hTr i (z + unit _ j) _).2.trans
      (mul_le_mul_of_nonneg_left (hTr j z Z).2 (by norm_num))).trans_eq (by ring)
  have hScale : ‖((aC S)^2)⁻¹‖ = (a0 S)⁻¹ ^ 2 := by
    rw [norm_inv, norm_pow, retainedVertex_aC_norm, inv_pow]
  have hP (z : Fine) (hz : Blocks.d1 x z ≤ 2) : ‖(plaq V i j z : Mat) - 1‖ ≤ Φ :=
    retainedVertexSharp_le_of_d1 x z (i, j)
      (fun (ij : Fin 4 × Fin 4) w => (plaq V ij.1 ij.2 w : Mat) - 1) hz
  have hA : 0 ≤ (a0 S)⁻¹ ^ 2 := sq_nonneg _
  constructor
  · let Z := f (x + unit _ i + unit _ j)
    let T := Ad (V j x * V i (x + unit _ j)) Z
    have hAd := VecCommutatorIII.Ad_near_one (plaq V i j x) ((hPlaquette i j x).trans (by norm_num)) T
    rw [D1_D0, norm_smul, hScale]
    change (a0 S)⁻¹ ^ 2 * ‖Ad (plaq V i j x) T - T‖ ≤ _
    have hh : ‖Ad (plaq V i j x) T - T‖ ≤ 4 * Φ * (4 * ‖Z‖) :=
      hAd.trans (mul_le_mul (mul_le_mul_of_nonneg_left (hP x (retainedVertex_near_self x)) (by norm_num))
        (hForward x Z) (norm_nonneg _) (by positivity))
    exact (mul_le_mul_of_nonneg_left hh hA).trans_eq (by dsimp only [E, Φ, Z]; ring)
  · let z := x - unit _ i - unit _ j
    let Z := f z
    let T := Ad (plaq V i j z)⁻¹ Z - Z
    have hAd := landau_Ad_inv_near_one (plaq V i j z) ((hPlaquette i j z).trans (by norm_num)) Z
    rw [kappaT, norm_smul, hScale]
    change (a0 S)⁻¹ ^ 2 * ‖Ad (V j z * V i (z + unit _ j))⁻¹ T‖ ≤ _
    have hh := hAd.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hP z (retainedVertex_near_sub_sub x i j)) (by norm_num)) (norm_nonneg Z))
    exact (mul_le_mul_of_nonneg_left ((hBackward z T).trans
      (mul_le_mul_of_nonneg_left hh (by norm_num))) hA).trans_eq (by dsimp only [E, Φ, Z, z]; ring)

end

end CoreLean.WalkLocal
