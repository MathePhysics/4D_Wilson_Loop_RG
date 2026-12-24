module

public import CoreLean.RetainedTriplePhysicalTranspose
public import CoreLean.RetainedDivergenceFixedInputBounds

@[expose] public section

/-! Quantitative bounds for the actual source triple of the gradient. -/

namespace CoreLean.WalkLocal

open Lattices LatticePaths SeqDom SequenceIndex SequenceAverages SequenceOperators PairConcrete
  SmallFieldBlocks SFBounds BlockFormDirichlet ConcretePairing RetainedVariational
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Scalars" => Form0 N (SequenceAverages.N0 S)
local notation "Tensors" => Form2 N (SequenceAverages.N0 S)
local notation "Source" => Tensors × Scalars × Forms
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Rows[" ΩD "]" => (retainedLayerBonds S ΩD → Mat)
local notation "Space[" hG "," ΩD "]" => retainedTripleFineSpace hG ΩD
local notation "v[" w "," A "]" => landauValueNorm w (-3) A
local notation "p[" A "]" => landauValueNorm (fun _ => 1) (-3) A
local notation "u[" A "]" => landauValueNorm (fun _ => 1) (-1) A
local notation "RM" => ((S.R * S.L^S.mM : ℕ) : ℝ)

private theorem tripleHolder_neg {ι : Type} [Finite ι] (V : Cfg) (w : Bp S → ℝ) (β : ℝ)
    (f : ι → Scalars) : landauLocalHolderNorm V w β (-2) (-f) = landauLocalHolderNorm V w β (-2) f := by
  have h (A B : Mat) : ‖(-A) - (-B)‖ = ‖A - B‖ := by rw [neg_sub_neg, norm_sub_rev]
  simp only [landauLocalHolderNorm, Pi.neg_apply, norm_neg, Ad_neg, h]

/-- The covariant derivative terms and the four value terms of the gradient
enter the same source norm, with the value terms compressed to the physical bonds. -/
theorem retainedTriple_gradient_source_norm (hG : G.LieInput) (D : Set Fine) (V : Cfg)
    (w : Bp S → ℝ) (hw : ∀ y, 0 < w y) (β : ℝ) (s : Source) (n d e : Forms) :
    retainedDivergenceOperatorSourceNorm V w β (-s.1) (-s.2.1)
      (piF1 hG D (n - s.2.2 - d - e)) ≤
        (1 + Real.sqrt N) * retainedDivergenceOperatorSourceNorm V w β s.1 s.2.1 s.2.2 +
          v[w, piF1 hG D n] + Real.sqrt N * (v[w,d] + v[w,e]) := by
  let P := piF1 hG D
  let K (ij : Fin 4 × Fin 4) := s.1 ij.1 ij.2
  let ψ (_ : Unit) := s.2.1
  let R := landauLocalHolderNorm V w β (-2) K + landauLocalHolderNorm V w β (-2) ψ
  let f := s.2.2
  have hR : 0 ≤ R := by
    obtain ⟨y⟩ : Nonempty (Bp S) := ⟨⟨bc S.toDomSeq 0, bc_mem_detB S 0⟩⟩
    exact add_nonneg (solution_holder_local_norm_nonneg V w hw β (-2) K y)
      (solution_holder_local_norm_nonneg V w hw β (-2) ψ y)
  have hf : 0 ≤ v[w,f] := solution_holder_norm_nonneg w (fun y => (hw y).le) (-3) f
  have hP (A : Forms) : v[w,P A] ≤ Real.sqrt N * v[w,A] :=
    retainedTripleCompression_value_bound hG D w (fun y => (hw y).le) (-3) A
  have hx := retainedTripleValueNorm_sub_le w (fun y => (hw y).le) (-3) (P n) (P f)
  have hy := retainedTripleValueNorm_sub_le w (fun y => (hw y).le) (-3) (P n - P f) (P d)
  have hz := retainedTripleValueNorm_sub_le w (fun y => (hw y).le) (-3) (P n - P f - P d) (P e)
  change landauLocalHolderNorm V w β (-2) (-K) + landauLocalHolderNorm V w β (-2) (-ψ) +
    v[w, P (n - f - d - e)] ≤
      (1 + Real.sqrt N) * (R + v[w,f]) + v[w,P n] + Real.sqrt N * (v[w,d] + v[w,e])
  rw [tripleHolder_neg, tripleHolder_neg, map_sub, map_sub, map_sub]
  change R + v[w, P n - P f - P d - P e] ≤ _
  have hPos := mul_nonneg (Real.sqrt_nonneg (N : ℝ)) hR
  linarith only [hx,hy,hz,hP f,hP d,hP e,hPos,hf]

/-- The first physical moment of the gradient, with the lift applied
only to the supported part of the cubic action gradient. -/
theorem retainedTriple_gradient_first_moment (hG : G.LieInput) (ΩD : Set Torus) (V : Cfg)
    (op : RetainedTripleOperators hG ΩD) (w : Bp S → ℝ) (Y T : Forms)
    {BT CΔ M : ℝ} (hBT : 0 ≤ BT)
    (hY : v[w,piF1 hG (S.ef ⁻¹' ΩD) Y] ≤ M)
    (hHt : ∀ W, retainedTripleLayerOrderThreeNorm ΩD w
      (retainedDivergenceLiftTranspose ΩD (retainedTripleLift hG ΩD op) W) ≤ BT * v[w,W])
    (hΔ : retainedTripleLayerOrderThreeNorm ΩD w
      (retainedDivergenceLiftTranspose ΩD (retainedTripleLift hG ΩD op) (hessOp (aC S) hG V T)) ≤
        CΔ * landauFieldNorm V w T) :
    retainedTripleLayerOrderThreeNorm ΩD w (retainedDivergenceLiftTranspose ΩD
      (retainedTripleLift hG ΩD op) (Y + hessLin (aC S) hG (aC_ne S) V T)) ≤
        BT * M + CΔ * landauFieldNorm V w T := by
  let Ht := retainedDivergenceLiftTranspose ΩD (retainedTripleLift hG ΩD op)
  change retainedTripleLayerOrderThreeNorm ΩD w (Ht (Y + hessOp (aC S) hG V T)) ≤ _
  rw [map_add, ← retainedTripleLiftTranspose_support hG ΩD op Y]
  exact (retainedTripleLayerOrderThreeNorm_add_le ΩD w _ _).trans
    (add_le_add ((hHt _).trans (mul_le_mul_of_nonneg_left hY hBT)) hΔ)

/-- The actual three source components have the quadratic budget,
using the layer estimates on the genuine derivatives of D and D₃. -/
theorem retainedTriple_gradient_source_quadratic_at (hG : G.LieInput) (ΩD : Set Torus) (V : Cfg)
    (J : Forms) (op : RetainedTripleOperators hG ΩD) (D : Forms → Rows[ΩD])
    (F : Rows[ΩD] →ₗ[ℂ] Source) (A : Space[hG,ΩD])
    {β n a CF C₀ BT CΔ CJ Cd Cc : ℝ}
    (hn : 0 ≤ n) (ha : 0 ≤ a) (hna : n ≤ a)
    (hC₀ : 0 ≤ C₀) (hBT : 0 ≤ BT) (hCΔ : 0 ≤ CΔ) (hCd : 0 ≤ Cd) (hCc : 0 ≤ Cc) :
    let T := A.val - retainedTripleLift hG ΩD op (D A.val)
    let Ht := retainedDivergenceLiftTranspose ΩD (retainedTripleLift hG ΩD op)
    let nt (μ : Rows[ΩD]) := retainedTripleLayerOrderThreeNorm ΩD (fun _ => 1) μ
    let Q := fun src : Source => retainedDivergenceOperatorSourceNorm V (fun _ => 1) β src.1 src.2.1 src.2.2
    let Y := N0 (aC S) hG V T
    landauFieldNorm V (fun _ => 1) T ≤ 3 * n →
    Q (F (D A.val)) ≤ CF * n^2 →
    p[piF1 hG (S.ef ⁻¹' ΩD) Y] ≤ C₀ * n^2 →
    (∀ W, nt (Ht W) ≤ BT * p[W]) →
    nt (Ht (hessOp (aC S) hG V T)) ≤ CΔ * landauFieldNorm V (fun _ => 1) T →
    nt (Ht J) ≤ CJ →
    (∀ μ, p[retainedConstraintTranspose ΩD (fderiv ℂ D A.val).toLinearMap μ] ≤ Cd * n * nt μ) →
    (∀ μ, p[retainedConstraintTranspose ΩD
      (fderiv ℂ (fun X => D X - retainedConstraintQuadratic ΩD V X X) A.val).toLinearMap μ] ≤ Cc * n^2 * nt μ) →
    Q (retainedTripleGradientSource hG ΩD V J op D F A.val) ≤
      ((1 + Real.sqrt N) * CF + C₀ + Real.sqrt N * (Cd * (BT * C₀ * a + 3 * CΔ) + Cc * CJ)) * n^2 := by
  intro T Ht nt Q Y hT hF hY hHt hΔ hJ hd hc
  let μ₁ := Ht (Y + hessLin (aC S) hG (aC_ne S) V T)
  let d := retainedConstraintTranspose ΩD (fderiv ℂ D A.val).toLinearMap μ₁
  let c := retainedConstraintTranspose ΩD
    (fderiv ℂ (fun X => D X - retainedConstraintQuadratic ΩD V X X) A.val).toLinearMap (Ht J)
  have hμ₁ : nt μ₁ ≤ (BT * C₀ * a + 3 * CΔ) * n := by
    have hμ : nt μ₁ ≤ BT * (C₀ * n^2) + CΔ * landauFieldNorm V (fun _ => 1) T :=
      retainedTriple_gradient_first_moment hG ΩD V op (fun _ => 1) Y T hBT hY hHt hΔ
    have hSq : n^2 ≤ a * n := by rw [pow_two]; exact mul_le_mul_of_nonneg_right hna hn
    calc
      _ ≤ BT * (C₀ * n^2) + CΔ * landauFieldNorm V (fun _ => 1) T := hμ
      _ ≤ BT * (C₀ * (a * n)) + CΔ * (3 * n) :=
        add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hSq hC₀) hBT)
          (mul_le_mul_of_nonneg_left hT hCΔ)
      _ = _ := by ring
  have hD : p[d] ≤ (Cd * (BT * C₀ * a + 3 * CΔ)) * n^2 :=
    ((hd μ₁).trans (mul_le_mul_of_nonneg_left hμ₁ (mul_nonneg hCd hn))).trans_eq (by ring)
  have hC : p[c] ≤ (Cc * CJ) * n^2 :=
    ((hc (Ht J)).trans (mul_le_mul_of_nonneg_left hJ (mul_nonneg hCc (sq_nonneg n)))).trans_eq (by ring)
  have h := retainedTriple_gradient_source_norm hG (S.ef ⁻¹' ΩD) V (fun _ => 1)
    (fun _ => zero_lt_one) β (F (D A.val)) Y d c
  change Q (retainedTripleGradientSource hG ΩD V J op D F A.val) ≤ _ at h
  refine h.trans ?_
  have hSum := add_le_add (add_le_add (mul_le_mul_of_nonneg_left hF (by positivity : 0 ≤ 1 + Real.sqrt N)) hY)
    (mul_le_mul_of_nonneg_left (add_le_add hD hC) (Real.sqrt_nonneg (N : ℝ)))
  exact hSum.trans_eq (by ring)

/-- The unweighted quadratic gradient estimate on the physical domain.
The radius tests are the linearising and regional curvature cutoffs. -/
theorem retained_triple_gradient_quadratic (hG : G.LieInput) (ΩD : Set Torus) (V : Cfg)
    (J : Forms) (op : RetainedTripleOperators hG ΩD) (D : Forms → Rows[ΩD])
    (F : Rows[ΩD] →ₗ[ℂ] Source) (A : Space[hG,ΩD])
    {β B θ γ δ r r₃ κ κ' C₂ C₃ C_Q C_Q' ε a Csum CF₀ : ℝ}
    (hB : 0 ≤ B) (hθ : 0 ≤ θ) (hκ : 0 ≤ κ) (hγ : 0 ≤ γ)
    (hε : 0 ≤ ε) (hεh : ε ≤ 1/2) (hr₃ : 0 < r₃) (hC_Q : 0 ≤ C_Q) (hC_Q' : 0 ≤ C_Q')
    (ha : 0 ≤ a) (hCsum : 0 ≤ Csum) (hCF : 0 ≤ CF₀)
    (hRM : 8 * (S.L : ℝ)^2 ≤ RM) (hRM₀ : S.L ≤ S.R * S.L ^ S.mM)
    (hV : ∀ i x, V i x ∈ G.complexified) (hTrans : ∀ y : Bp S, VectorBlockTransports S V y 2)
    (hTr : ∀ i x (Z : Mat), ‖Ad (V i x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (V i x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (hP : ∀ j ≤ S.k, PlaqBound V (S.toDomSeq.Ω j ∩ nearD S (S.ef ⁻¹' ΩD))
      (ε * (a0 S / sp S.L S.k j)^2))
    (hSum : ∀ c : Bp S, (∑ y : Bp S, Real.exp (-(θ * dB S y c))) ≤ Csum)
    (hεSmall : (S.L : ℝ)^2 * ε ≤ (48 * Real.sqrt N)⁻¹)
    (hASmall : 3 * a ≤ (48 * Real.sqrt N)⁻¹ / (2 * S.L))
    (hRSmall : (S.L : ℝ) * (3 * a) < r)
    (hR₃Small : (S.L : ℝ) * (3 * a) ≤ r₃ / 2)
    (hOps : RetainedTripleOperatorBounds hG ΩD V op β B θ)
    (hR : RetainedConstraintRemainderAt ΩD V δ r r₃ C₂ C₃ C_Q C_Q')
    (hLinear : RetainedLinearisingPairAt ΩD V (retainedTripleLift hG ΩD op) (B * Real.sqrt N) θ r κ κ' D)
    (hA₃ : a < retainedLinearisingRadius S.L r κ κ' (B * Real.sqrt N))
    (hSmall : κ * (B * Real.sqrt N) * a ≤ 1)
    (hν : ∀ c, D A.val c ∈ G.lieC)
    (hF : ∀ ν, (∀ c, ν c ∈ G.lieC) →
      retainedDivergenceOperatorSourceNorm V (fun _ => 1) β (F ν).1 (F ν).2.1 (F ν).2.2 ≤
        CF₀ * retainedLinearisingLayerNorm ΩD (fun _ => 1) ν)
    (K : Tensors) (ψ : Scalars) (p : Forms)
    (hJ : J = landauDivergenceCurrent V K ψ p)
    (hWitness : RetainedPairDivergenceWitness G V J β γ K ψ p) :
    let n := landauFieldNorm V (fun _ => 1) A.val
    let C₀ := 36 * (56 * Real.sqrt N * (S.L : ℝ)^3 + 72 * (S.L : ℝ)^3 + 6 * (1024 * N) * (S.L : ℝ)^4)
    let BT := 4 * (N : ℝ) * B * Real.sqrt N * Csum
    let CΔ := (N : ℝ) * (B * Real.sqrt N) * Csum *
      (64 + 4 * (252 * (N : ℝ) * Real.sqrt N * Real.sqrt N * (S.L : ℝ)^3 * ε))
    let CJ := ((N : ℝ) * (B * Real.sqrt N) * Csum * (36 + 8 * (S.L : ℝ)^2 * Real.exp (6 * θ))) * γ
    let K₁ := 16 * (N : ℝ) * C_Q' * S.L
    let Kq := 32 * (N : ℝ) * C_Q * S.L
    let K₃ := (2 * (S.L : ℝ) / r₃) * K₁
    let Cd := 6 * K₁
    let Cc := Kq * (2 * κ * (B * Real.sqrt N)) + 9 * K₃ + 18 * BT * K₁^2
    let C := (1 + Real.sqrt N) * (2 * κ * CF₀) + C₀ +
      Real.sqrt N * (Cd * (BT * C₀ * a + 3 * CΔ) + Cc * CJ)
    BT * (K₁ * (3 * a)) ≤ 1/2 → n ≤ a →
    let f := retainedTripleGradientSource hG ΩD V J op D F A.val
    retainedDivergenceOperatorSourceNorm V (fun _ => 1) β f.1 f.2.1 f.2.2 ≤ C * n^2 := by
  intro n C₀ BT CΔ CJ K₁ Kq K₃ Cd Cc C hInv hn f
  let H := retainedTripleLift hG ΩD op
  let Ht := retainedDivergenceLiftTranspose ΩD H
  let T := A.val - H (D A.val)
  let Y := N0 (aC S) hG V T
  let w : Bp S → ℝ := fun _ => 1
  have hw : landauWeightOfRate θ w := retainedLinearisingWeight_one θ hθ
  have hA := (show u[A.val] ≤ n from le_max_left _ _).trans_lt (hn.trans_lt hA₃)
  have hBR : 0 ≤ B * Real.sqrt N := mul_nonneg hB (Real.sqrt_nonneg _)
  have hBT : 0 ≤ BT := by dsimp only [BT]; positivity
  have hC₀ : 0 ≤ C₀ := by dsimp only [C₀]; positivity
  have hCΔ : 0 ≤ CΔ := by dsimp only [CΔ]; positivity
  have hK₁ : 0 ≤ K₁ := by dsimp only [K₁]; positivity
  have hCd : 0 ≤ Cd := by dsimp only [Cd]; positivity
  have hCc : 0 ≤ Cc := by dsimp only [Cc,Kq,K₃]; positivity
  have hLift := fun ν => retainedTripleLift_response_bound hG ΩD V op hB hOps w hw ν
  have hDV := hLinear.value_bound A.val hA.le
  obtain ⟨_, hTA, hT⟩ := retainedDivergence_small_linearising_field ΩD V H D A.val hBR hκ hSmall hn hDV hLift
  have hTmax : landauFieldNorm V w T ≤ 3 * a := hT.trans
    (mul_le_mul_of_nonneg_left hn (by norm_num))
  have hU : u[T] ≤ 3 * n := (le_max_left _ _).trans hT
  have hUa : u[T] ≤ 3 * a := (le_max_left _ _).trans hTmax
  have hVrt (W : Forms) : retainedTripleLayerOrderThreeNorm ΩD w (Ht W) ≤ BT * p[W] :=
    retainedTripleLiftTranspose_value_bound hG ΩD V op hB hθ hOps hV hTrans hRM hCsum
      (σ := 0) (fun c => by simpa only [sub_zero] using hSum c) w (retainedLinearisingWeight_one 0 le_rfl) W
  have hHess : retainedTripleLayerOrderThreeNorm ΩD w (Ht (hessOp (aC S) hG V T)) ≤
      CΔ * landauFieldNorm V w T := by
    have h := retainedTriple_hessian_transpose_bound hG ΩD V op hB hθ (σ := 0) le_rfl hCsum hε hεh
      hOps hV hTrans (fun i x Z => (hTr i x Z).1) hRM
      ((Nat.succ_le_of_lt S.Lpos).trans hRM₀) hP
      (fun c => by simpa only [sub_zero] using hSum c) w (retainedLinearisingWeight_one 0 le_rfl) T
    simpa only [CΔ,zero_mul,Real.exp_zero,mul_one] using h
  have hJt : retainedTripleLayerOrderThreeNorm ΩD w (Ht J) ≤ CJ := by
    rw [hJ]
    exact retainedTriple_current_transpose_bound hG ΩD V op hB hθ hγ hCsum hOps hV hTrans hRM hSum
      K ψ p (hJ ▸ hWitness)
  have hLie : T ∈ lieForms hG := (lieForms hG).sub_mem (retainedTripleFineSpace_mem_lie hG ΩD A)
    (retainedTripleLift_mem hG ΩD op (D A.val))
  let T' : lieForms hG := ⟨T,hLie⟩
  have hY : p[piF1 hG (S.ef ⁻¹' ΩD) Y] ≤ C₀ * n^2 := by
    have h := retained_cubic_gradient_regional S hG (S.ef ⁻¹' ΩD) hRM₀ V hV hε hεSmall
      hP hTr T' (hTmax.trans hASmall)
    let b := 56 * Real.sqrt N * (S.L : ℝ)^3 + 72 * (S.L : ℝ)^3 + 6 * (1024 * N) * (S.L : ℝ)^4
    have hb : 0 ≤ 4 * b := by dsimp only [b]; positivity
    calc
      _ ≤ 4 * b * landauFieldNorm V w T ^ 2 := h
      _ ≤ 4 * b * (3 * n)^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀
        (landauFieldNorm_nonneg V w (fun _ => zero_le_one) T) hT 2) hb
      _ = _ := by dsimp only [b,C₀]; ring
  have hF' : retainedDivergenceOperatorSourceNorm V w β (F (D A.val)).1 (F (D A.val)).2.1 (F (D A.val)).2.2 ≤
      (2 * κ * CF₀) * n^2 := by
    have hup := pow_le_pow_left₀ (retainedLinearisingValue_nonneg w (fun _ => zero_le_one) A.val)
      (show u[A.val] ≤ n from le_max_left _ _) 2
    exact ((hF (D A.val) hν).trans (mul_le_mul_of_nonneg_left (hDV.trans
      (mul_le_mul_of_nonneg_left hup (by positivity))) hCF)).trans_eq (by ring)
  have hAD := hLinear.analytic A.val hA.le
  have hEq := retainedDivergence_linearising_local_equation ΩD V H D hLinear A.val hA
  have hInv' : BT * (K₁ * u[T]) ≤ 1/2 := by
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_left hUa (mul_nonneg hBT hK₁)).trans
      (by rw [mul_assoc]; exact hInv)
  have ht (μ : Rows[ΩD]) :=
    retainedDivergence_actual_linearising_transposes_of_size_of_adjoint ΩD H Ht
      (retainedDivergence_liftTranspose_pair ΩD H) V D A.val
      hr₃ hC_Q hC_Q' hBT hR hAD hEq
      (fun W => (retainedTripleLayerOrderThreeNorm_one ΩD (Ht W)).symm.trans_le (hVrt W))
      ((mul_le_mul_of_nonneg_left hUa (by positivity)).trans_lt hRSmall)
      ((mul_le_mul_of_nonneg_left hUa (by positivity)).trans hR₃Small)
      hInv' hU hTA μ
  exact retainedTriple_gradient_source_quadratic_at hG ΩD V J op D F A
    (landauFieldNorm_nonneg V w (fun _ => zero_le_one) A.val) ha hn hC₀ hBT hCΔ hCd hCc
    hT hF' hY hVrt hHess hJt
    (fun μ => by dsimp only; rw [retainedTripleLayerOrderThreeNorm_one]; exact (ht μ).1)
    (fun μ => by dsimp only; rw [retainedTripleLayerOrderThreeNorm_one]; exact (ht μ).2)

end

end CoreLean.WalkLocal
