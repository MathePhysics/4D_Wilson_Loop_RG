module

public import CoreLean.JacLog
public import CoreLean.RelativeAverageLinear
public import CoreLean.OpNorm

@[expose] public section

/-!
# `lem:jacobian-factor`: the maps of `𝔤^c` which preserve `𝔤`

`𝔤` is the real space of the Hermitian matrices of the Lie algebra (`G.lie`) and `𝔤^c = 𝔤 + i𝔤` (`G.lieC`).
* `restrC`, `restrR`: a linear map of the matrices which preserves `𝔤^c`, resp. `𝔤`, as a map of `𝔤^c`, resp. `𝔤`;
  `norm_restrC_le`: the norm of the restriction is at most that of the map.
* `basisC`: a real basis of `𝔤` is a complex basis of `𝔤^c` (`A + iB = 0` with Hermitian `A`, `B` forces
  `A = B = 0`); `toMatrix_restrC`: in these bases the matrix of a map which preserves `𝔤` is real, so that
  `det_restrC`, `trace_restrC`: its complex determinant and trace on `𝔤^c` are the real ones on `𝔤`.
-/

open Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace JacReal

open RelativeAverage

variable {N : ℕ} {G : GaugeGroup N} (hG : G.LieInput)

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- `𝔤^c` as a complex space. -/
abbrev VC := G.lieCSubmodule hG

/-- `𝔤` as a real space. -/
abbrev VR := G.lieSubmodule hG

/-- **The restriction to `𝔤^c`** of a map which preserves it. -/
def restrC (T : Mat →L[ℂ] Mat) (hT : ∀ X ∈ G.lieC, T X ∈ G.lieC) : VC hG →L[ℂ] VC hG :=
  (T.comp (VC hG).subtypeL).codRestrict (VC hG) fun x =>
    (GaugeGroup.mem_lieCSubmodule hG).2 (hT x ((GaugeGroup.mem_lieCSubmodule hG).1 x.2))

lemma restrC_apply (T : Mat →L[ℂ] Mat) (hT : ∀ X ∈ G.lieC, T X ∈ G.lieC) (x : VC hG) :
    ((restrC hG T hT x : VC hG) : Mat) = T x := rfl

lemma norm_restrC_le (T : Mat →L[ℂ] Mat) (hT : ∀ X ∈ G.lieC, T X ∈ G.lieC) : ‖restrC hG T hT‖ ≤ ‖T‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => by
    rw [← Submodule.norm_coe, restrC_apply, ← Submodule.norm_coe x]
    exact T.le_opNorm _

/-- **The restriction to `𝔤`** of a complex linear map which preserves it, as a real linear map. -/
def restrR (T : Mat →L[ℂ] Mat) (hT : ∀ A ∈ G.lie, T A ∈ G.lie) : VR hG →ₗ[ℝ] VR hG :=
  ((T.toLinearMap.restrictScalars ℝ).comp (VR hG).subtype).codRestrict (VR hG) fun x =>
    (GaugeGroup.mem_lieSubmodule hG).2 (hT x ((GaugeGroup.mem_lieSubmodule hG).1 x.2))

lemma restrR_apply (T : Mat →L[ℂ] Mat) (hT : ∀ A ∈ G.lie, T A ∈ G.lie) (x : VR hG) :
    ((restrR hG T hT x : VR hG) : Mat) = T x := rfl

/-- The real basis of `𝔤`. -/
abbrev basisR := Module.finBasis ℝ (VR hG)

abbrev Idx := Fin (Module.finrank ℝ (VR hG))

/-- The vectors of the real basis as elements of `𝔤^c`. -/
def vecC (i : Idx hG) : VC hG :=
  ⟨(basisR hG i : Mat), (GaugeGroup.mem_lieCSubmodule hG).2
    (G.lie_subset_lieC ((GaugeGroup.mem_lieSubmodule hG).1 (basisR hG i).2))⟩

lemma herm_of_lie {A : Mat} (hA : A ∈ G.lie) : Aᴴ = A := hA.1

/-- A real combination of the basis vectors as a matrix. -/
lemma coe_sum_real (r : Idx hG → ℝ) :
    ((∑ i, r i • basisR hG i : VR hG) : Mat) = ∑ i, ((r i : ℝ) : ℂ) • (basisR hG i : Mat) := by
  rw [Submodule.coe_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Submodule.coe_smul_of_tower, Complex.coe_smul]

lemma linearIndependent_vecC : LinearIndependent ℂ (vecC hG) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hc' : ∑ i, c i • (basisR hG i : Mat) = 0 := by
    have := congrArg (fun x : VC hG => (x : Mat)) hc
    simpa [Submodule.coe_sum, vecC] using this
  set A : VR hG := ∑ i, (c i).re • basisR hG i
  set B : VR hG := ∑ i, (c i).im • basisR hG i
  have hAB : (A : Mat) + Complex.I • (B : Mat) = 0 := by
    rw [coe_sum_real, coe_sum_real, Finset.smul_sum, ← Finset.sum_add_distrib, ← hc']
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_smul, ← add_smul]
    congr 1
    rw [mul_comm]
    exact Complex.re_add_im (c i)
  have hAh : (A : Mat)ᴴ = A := herm_of_lie ((GaugeGroup.mem_lieSubmodule hG).1 A.2)
  have hBh : (B : Mat)ᴴ = B := herm_of_lie ((GaugeGroup.mem_lieSubmodule hG).1 B.2)
  have hstar : (A : Mat) - Complex.I • (B : Mat) = 0 := by
    have := congrArg Matrix.conjTranspose hAB
    rwa [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hAh, hBh, Complex.star_def, Complex.conj_I,
      neg_smul, ← sub_eq_add_neg, Matrix.conjTranspose_zero] at this
  have e1 : (A : Mat) = -(Complex.I • (B : Mat)) := eq_neg_of_add_eq_zero_left hAB
  have e2 : (A : Mat) = Complex.I • (B : Mat) := sub_eq_zero.1 hstar
  have hIB : Complex.I • (B : Mat) = 0 := by
    have h2 : Complex.I • (B : Mat) + Complex.I • (B : Mat) = 0 := by
      nth_rewrite 1 [← e2]; rw [e1, neg_add_cancel]
    rw [← two_smul ℂ] at h2
    exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
  have hB0 : (B : Mat) = 0 := (smul_eq_zero.1 hIB).resolve_left Complex.I_ne_zero
  have hA0 : (A : Mat) = 0 := by rw [e2, hIB]
  have hre : ∀ i, (c i).re = 0 := by
    have hA0' : A = 0 := Subtype.ext hA0
    have := (Fintype.linearIndependent_iff.1 (basisR hG).linearIndependent) (fun i => (c i).re) hA0'
    exact this
  have him : ∀ i, (c i).im = 0 := by
    have hB0' : B = 0 := Subtype.ext hB0
    exact (Fintype.linearIndependent_iff.1 (basisR hG).linearIndependent) (fun i => (c i).im) hB0'
  intro i
  exact Complex.ext (hre i) (him i)

lemma span_vecC : ⊤ ≤ Submodule.span ℂ (Set.range (vecC hG)) := by
  rintro ⟨X, hX⟩ -
  obtain ⟨A, hA, B, hB, rfl⟩ := (GaugeGroup.mem_lieCSubmodule hG).1 hX
  set a : VR hG := ⟨A, (GaugeGroup.mem_lieSubmodule hG).2 hA⟩
  set b : VR hG := ⟨B, (GaugeGroup.mem_lieSubmodule hG).2 hB⟩
  have ha := (basisR hG).sum_repr a
  have hb := (basisR hG).sum_repr b
  have hsum : (⟨A + Complex.I • B, hX⟩ : VC hG) =
      ∑ i, (((basisR hG).repr a i : ℂ) + Complex.I * ((basisR hG).repr b i : ℂ)) • vecC hG i := by
    apply Subtype.ext
    have hA' : A = ∑ i, (((basisR hG).repr a i : ℝ) : ℂ) • (basisR hG i : Mat) := by
      rw [← coe_sum_real, ha]
    have hB' : B = ∑ i, (((basisR hG).repr b i : ℝ) : ℂ) • (basisR hG i : Mat) := by
      rw [← coe_sum_real, hb]
    have hterm : ∀ i, (((((basisR hG).repr a i : ℂ) + Complex.I * ((basisR hG).repr b i : ℂ)) • vecC hG i :
        VC hG) : Mat) = (((basisR hG).repr a i : ℝ) : ℂ) • (basisR hG i : Mat) +
          Complex.I • ((((basisR hG).repr b i : ℝ) : ℂ) • (basisR hG i : Mat)) := fun i => by
      show (((basisR hG).repr a i : ℂ) + Complex.I * ((basisR hG).repr b i : ℂ)) • (basisR hG i : Mat) = _
      rw [add_smul, mul_smul]
    rw [Submodule.coe_sum, Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_add_distrib, ← Finset.smul_sum,
      ← hA', ← hB']
  rw [hsum]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- **The real basis of `𝔤` as a complex basis of `𝔤^c`.** -/
def basisC : Module.Basis (Idx hG) ℂ (VC hG) := Module.Basis.mk (linearIndependent_vecC hG) (span_vecC hG)

lemma basisC_apply (i : Idx hG) : basisC hG i = vecC hG i := Module.Basis.mk_apply _ _ _

/-- **The matrix of a map which preserves `𝔤`** in the basis `basisC` is real. -/
lemma toMatrix_restrC (T : Mat →L[ℂ] Mat) (hT : ∀ X ∈ G.lieC, T X ∈ G.lieC) (hTr : ∀ A ∈ G.lie, T A ∈ G.lie) :
    LinearMap.toMatrix (basisC hG) (basisC hG) (restrC hG T hT : VC hG →ₗ[ℂ] VC hG) =
      (LinearMap.toMatrix (basisR hG) (basisR hG) (restrR hG T hTr)).map (fun r : ℝ => (r : ℂ)) := by
  ext i j
  rw [LinearMap.toMatrix_apply, Matrix.map_apply, LinearMap.toMatrix_apply]
  set r := (basisR hG).repr (restrR hG T hTr (basisR hG j))
  have hr := (basisR hG).sum_repr (restrR hG T hTr (basisR hG j))
  have himg : (restrC hG T hT (basisC hG j) : VC hG) = ∑ k, ((r k : ℝ) : ℂ) • basisC hG k := by
    apply Subtype.ext
    rw [restrC_apply, basisC_apply, Submodule.coe_sum]
    simp only [Submodule.coe_smul, basisC_apply, vecC]
    rw [← coe_sum_real, hr, restrR_apply]
  rw [ContinuousLinearMap.coe_coe, himg, (basisC hG).repr_sum_self]

/-- **The complex determinant on `𝔤^c` of a map which preserves `𝔤` is its real determinant on `𝔤`.** -/
theorem det_restrC (T : Mat →L[ℂ] Mat) (hT : ∀ X ∈ G.lieC, T X ∈ G.lieC) (hTr : ∀ A ∈ G.lie, T A ∈ G.lie) :
    LinearMap.det (restrC hG T hT : VC hG →ₗ[ℂ] VC hG) = ((LinearMap.det (restrR hG T hTr) : ℝ) : ℂ) := by
  rw [← LinearMap.det_toMatrix (basisC hG), toMatrix_restrC hG T hT hTr, ← LinearMap.det_toMatrix (basisR hG)]
  exact (Complex.ofRealHom.map_det _).symm

/-- **The complex trace on `𝔤^c` of a map which preserves `𝔤` is its real trace on `𝔤`.** -/
theorem trace_restrC (T : Mat →L[ℂ] Mat) (hT : ∀ X ∈ G.lieC, T X ∈ G.lieC) (hTr : ∀ A ∈ G.lie, T A ∈ G.lie) :
    LinearMap.trace ℂ (VC hG) (restrC hG T hT : VC hG →ₗ[ℂ] VC hG) =
      ((LinearMap.trace ℝ (VR hG) (restrR hG T hTr) : ℝ) : ℂ) := by
  rw [LinearMap.trace_eq_matrix_trace ℂ (basisC hG), toMatrix_restrC hG T hT hTr,
    LinearMap.trace_eq_matrix_trace ℝ (basisR hG)]
  simp [Matrix.trace]

/-! ### The determinant of `Ad_g` on `𝔤` -/

/-- The real scalar product `⟨A, B⟩ = re ntr(AB)` of Hermitian matrices. -/
def beta (A B : Mat) : ℝ := (ntr (A * B)).re

lemma beta_Ad (W : (Matrix (Fin N) (Fin N) ℂ)ˣ) (A B : Mat) : beta (Ad W A) (Ad W B) = beta A B := by
  unfold beta ntr Ad
  congr 2
  have e : (W : Mat) * A * ((W⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat) * ((W : Mat) * B *
      ((W⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat)) = (W : Mat) * (A * B) * ((W⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat) := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc ((W⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat) (W : Mat), Units.inv_mul, Matrix.one_mul]
  rw [e, Matrix.trace_mul_cycle, Units.inv_mul, Matrix.one_mul]

lemma beta_sum (a c : Idx hG → ℝ) :
    beta (∑ k, ((a k : ℝ) : ℂ) • (basisR hG k : Mat)) (∑ l, ((c l : ℝ) : ℂ) • (basisR hG l : Mat)) =
      ∑ k, ∑ l, a k * c l * beta (basisR hG k : Mat) (basisR hG l : Mat) := by
  unfold beta ntr
  rw [Finset.sum_mul, Matrix.trace_sum, Finset.mul_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum, Matrix.trace_sum, Finset.mul_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
  rw [show (N : ℂ)⁻¹ * ((a k : ℂ) * ((c l : ℂ) * ((basisR hG k : Mat) * (basisR hG l : Mat)).trace)) =
    ((a k * c l : ℝ) : ℂ) * ((N : ℂ)⁻¹ * ((basisR hG k : Mat) * (basisR hG l : Mat)).trace) by push_cast; ring,
    Complex.re_ofReal_mul]

lemma beta_self_pos {A : Mat} (hA : A ∈ G.lie) (h0 : A ≠ 0) : 0 < beta A A := by
  have he : beta A A = hs2 A := by
    unfold beta hs2
    rw [herm_of_lie hA]
  rw [he]
  rcases (hs2_nonneg A).eq_or_lt with h | h
  · exfalso
    have h1 : hs A = 0 := by unfold hs; rw [← h, Real.sqrt_zero]
    have h2 := opNorm_le_sqrt_mul_hs A
    rw [h1, mul_zero] at h2
    exact h0 (norm_le_zero_iff.1 h2)
  · exact h

/-- **`det(Ad_g|_𝔤)² = 1`** for `g ∈ G`: `Ad_g` preserves the positive definite form `re ntr(AB)` on `𝔤`, so that its
matrix `M` satisfies `MᵀPM = P` with the Gram matrix `P`, `det P ≠ 0`. -/
theorem det_Ad_sq {W : (Matrix (Fin N) (Fin N) ℂ)ˣ} (hW : W ∈ G.carrier) :
    LinearMap.det (restrR hG (AdL W) fun _ hA => G.Ad_mem_lie hW hA) ^ 2 = 1 := by
  set T := restrR hG (AdL W) fun A hA => G.Ad_mem_lie hW hA with hT
  set b := basisR hG
  set M := LinearMap.toMatrix b b T with hM
  set P : Matrix (Idx hG) (Idx hG) ℝ := Matrix.of fun i j => beta (b i : Mat) (b j : Mat) with hP
  -- the images of the basis vectors
  have himg : ∀ j, Ad W (b j : Mat) = ∑ k, ((M k j : ℝ) : ℂ) • (b k : Mat) := fun j => by
    have hr := b.sum_repr (T (b j))
    have : ((T (b j) : VR hG) : Mat) = Ad W (b j : Mat) := rfl
    rw [← this]
    conv_lhs => rw [← hr]
    rw [coe_sum_real]
    simp only [hM, LinearMap.toMatrix_apply]
    rfl
  have hinv : Mᵀ * P * M = P := by
    ext i j
    have h1 : beta (Ad W (b i : Mat)) (Ad W (b j : Mat)) = beta (b i : Mat) (b j : Mat) := beta_Ad W _ _
    rw [himg i, himg j, beta_sum] at h1
    rw [show P i j = beta (b i : Mat) (b j : Mat) from rfl, ← h1]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, hP, Matrix.of_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  have hP0 : P.det ≠ 0 := by
    intro h0
    obtain ⟨x, hx, hPx⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    set A : Mat := ∑ k, ((x k : ℝ) : ℂ) • (b k : Mat)
    have hA : A ∈ G.lie := by
      have := (∑ k, x k • b k : VR hG).2
      rw [GaugeGroup.mem_lieSubmodule, coe_sum_real] at this
      exact this
    have hA0 : A ≠ 0 := fun hA0 => by
      have : (∑ k, x k • b k : VR hG) = 0 := Subtype.ext (by rw [coe_sum_real]; exact hA0)
      exact hx (funext fun k => Fintype.linearIndependent_iff.1 b.linearIndependent x this k)
    have hbeta : beta A A = x ⬝ᵥ (P *ᵥ x) := by
      rw [beta_sum]
      simp only [dotProduct, Matrix.mulVec, hP, Matrix.of_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
      ring
    rw [hPx, dotProduct_zero] at hbeta
    exact (beta_self_pos hA hA0).ne' hbeta
  have hdet := congrArg Matrix.det hinv
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at hdet
  rw [← LinearMap.det_toMatrix b]
  show M.det ^ 2 = 1
  have : (M.det ^ 2 - 1) * P.det = 0 := by linear_combination hdet
  exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right hP0)

/-- **`det(Ad_g|_𝔤) = 1`** for `g` in a connected `G`: the determinant is continuous in `g` with values `±1`, and `1`
at the unit. -/
theorem det_Ad_one (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ))
    {W : (Matrix (Fin N) (Fin N) ℂ)ˣ} (hW : W ∈ G.carrier) :
    LinearMap.det (restrR hG (AdL W) fun _ hA => G.Ad_mem_lie hW hA) = 1 := by
  classical
  set b := basisR hG
  -- the coordinates of the basis, extended to all matrices
  have hext : ∀ i, ∃ g : Mat →ₗ[ℝ] ℝ, g.comp (VR hG).subtype = b.coord i := fun i =>
    LinearMap.exists_extend (b.coord i)
  choose g hg using hext
  have hgc : ∀ i, Continuous (g i) := fun i => LinearMap.continuous_of_finiteDimensional _
  have hgv : ∀ i (x : VR hG), g i (x : Mat) = b.repr x i := fun i x => by
    have := LinearMap.congr_fun (hg i) x
    simpa [Module.Basis.coord_apply] using this
  -- the determinant as a continuous function of the units
  set F : (Matrix (Fin N) (Fin N) ℂ)ˣ → ℝ := fun V =>
    Matrix.det (Matrix.of fun i j => g i (Ad V (b j : Mat))) with hF
  have hFc : Continuous F := by
    refine Continuous.matrix_det ?_
    refine continuous_pi fun i => continuous_pi fun j => ?_
    simp only [Matrix.of_apply, Ad]
    exact (hgc i).comp ((Units.continuous_val.mul continuous_const).mul Units.continuous_coe_inv)
  have hFeq : ∀ V (hV : V ∈ G.carrier), F V = LinearMap.det (restrR hG (AdL V) fun A hA => G.Ad_mem_lie hV hA) :=
    fun V hV => by
      rw [← LinearMap.det_toMatrix b]
      refine congrArg Matrix.det (Matrix.ext fun i j => ?_)
      rw [Matrix.of_apply, LinearMap.toMatrix_apply, ← hgv]
      rfl
  have hsq : ∀ V ∈ G.carrier, F V ^ 2 = 1 := fun V hV => by rw [hFeq V hV]; exact det_Ad_sq hG hV
  have hF1 : F 1 = 1 := by
    rw [hFeq 1 G.carrier.one_mem]
    have : (restrR hG (AdL 1) fun A hA => G.Ad_mem_lie G.carrier.one_mem hA) = LinearMap.id := by
      refine LinearMap.ext fun x => Subtype.ext ?_
      show Ad 1 (x : Mat) = x
      simp [Ad]
    rw [this, LinearMap.det_id]
  -- the image of the connected set `G` is an interval containing `1` in `{-1, 1}`
  have himg : IsPreconnected (F '' (G.carrier : Set _)) := hconn.isPreconnected.image F hFc.continuousOn
  have h1 : (1 : ℝ) ∈ F '' (G.carrier : Set _) := ⟨1, G.carrier.one_mem, hF1⟩
  have hWv : F W ∈ F '' (G.carrier : Set _) := ⟨W, hW, rfl⟩
  have hW2 := hsq W hW
  have hcases : F W = 1 ∨ F W = -1 := by
    have : (F W - 1) * (F W + 1) = 0 := by linear_combination hW2
    rcases mul_eq_zero.1 this with h | h
    · left; linarith
    · right; linarith
  rw [← hFeq W hW]
  rcases hcases with h | h
  · exact h
  · exfalso
    have h0 : (0 : ℝ) ∈ F '' (G.carrier : Set _) :=
      himg.Icc_subset (h ▸ hWv) h1 ⟨by norm_num, by norm_num⟩
    obtain ⟨V, hV, hV0⟩ := h0
    have := hsq V hV
    rw [hV0] at this
    norm_num at this

/-- **The complex determinant of `Ad_g` on `𝔤^c` is `1`** for `g` in a connected `G`. -/
theorem det_restrC_Ad (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ))
    {W : (Matrix (Fin N) (Fin N) ℂ)ˣ} (hW : W ∈ G.carrier) :
    LinearMap.det (restrC hG (AdL W) (fun _ hX => G.Ad_mem_lieC_of_mem hW hX) : VC hG →ₗ[ℂ] VC hG) = 1 := by
  have h := det_restrC hG (AdL W) (fun X hX => G.Ad_mem_lieC_of_mem hW hX) (fun A hA => G.Ad_mem_lie hW hA)
  rw [det_Ad_one hG hconn hW, Complex.ofReal_one] at h
  exact h

end JacReal
end CoreLean

end
