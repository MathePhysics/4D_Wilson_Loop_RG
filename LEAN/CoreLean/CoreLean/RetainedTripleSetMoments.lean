module

public import CoreLean.RetainedTripleSetTransposeBounds

@[expose] public section

/-! The current, curvature and value moments of the restricted transpose. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceIndex SequenceAverages SequenceOperators PairConcrete
  SFBounds BlockFormDirichlet SmallFieldBlocks Transports
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Tensors" => Form2 N (SequenceAverages.N0 S)
local notation "Scalars" => Form0 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Rows[" Z "]" => (retainedTripleSetRows Z → Mat)
local notation "spc[" x "]" => vectorBlockSpacing S x
local notation "RM" => ((S.R*S.L^S.mM : ℕ) : ℝ)

/-- A regional Hölder norm bounds the value at each site of the region. -/
theorem retainedTripleSet_holder_site_value {ι : Type} [Finite ι]
    (Z : Set Torus) (V : Cfg) (w : Bp S → ℝ) (hw : ∀ y, 0 ≤ w y)
    (β : ℝ) (f : ι → Fine → Mat) (i : ι) (x : Fine) (hx : S.ef x ∈ Z) :
    landauSiteWeight w x * (spc[x])^2 * ‖f i x‖ ≤ retainedTripleSetHolder Z V w β (-2) f := by
  let y : Bp S := ⟨bc S.toDomSeq x,bc_mem_detB S x⟩
  let j (b : Bp S) := S.toDomSeq.sc b.val
  let C (b : Bp S) : Set Fine := {z | S.ef z ∈ Z ∧ Blocks.dinf b.val z < S.L^(j b)}
  let v (b : Bp S) := sSup {t | ∃ i z, z ∈ C b ∧ t = ‖f i z‖}
  let m (b : Bp S) := sSup {t | ∃ i z z' path, z ∈ C b ∧ z' ∈ C b ∧ z ≠ z' ∧
    Blocks.d1 z z' ≤ S.L^(j b) ∧ IsShortest z z' path ∧
    t = ((Blocks.d1 z z' : ℝ) / (S.L : ℝ)^(j b))^(-β) * ‖Ad (V.hol path) (f i z') - f i z‖}
  let g (b : Bp S) := w b * (a0 S * aB S b)^(-(-2 : ℝ)) * (v b+m b)
  have hx' : x ∈ C y := by
    refine ⟨hx,?_⟩
    rw [Blocks.dinf_comm]
    exact_mod_cast dinf_lt_of_blk S (mem_blk_bc S x)
  have hBdd : BddAbove {t | ∃ i z, z ∈ C y ∧ t = ‖f i z‖} := by
    refine (Set.finite_range (fun p : ι × Fine => ‖f p.1 p.2‖)).bddAbove.mono ?_
    rintro _ ⟨j,z,_,rfl⟩
    exact ⟨(j,z),rfl⟩
  have hv : ‖f i x‖ ≤ v y := le_csSup hBdd ⟨i,x,hx',rfl⟩
  have hm : 0 ≤ m y := by
    apply Real.sSup_nonneg
    rintro t ⟨_,_,_,_,_,_,_,_,_,rfl⟩
    positivity
  have he : a0 S*aB S y = spc[x] := by unfold aB vectorBlockSpacing y; rw [sc_bc]
  have hg : g y ≤ retainedTripleSetHolder Z V w β (-2) f :=
    le_ciSup (Set.finite_range g).bddAbove y
  have h := mul_le_mul_of_nonneg_left (hv.trans (le_add_of_nonneg_right hm))
    (mul_nonneg (hw y) (sq_nonneg (spc[x])))
  exact h.trans (by simpa only [g,he,neg_neg,show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast] using hg)

/-- The regional value norm dominates each value that it includes. -/
theorem retainedTripleSet_value_site {ι : Type} [Finite ι] (Z : Set Torus) (w : Bp S → ℝ)
    (σ : ℝ) (f : ι → Fine → Mat) (i : ι) (x : Fine) (hx : S.ef x ∈ Z) :
    landauSiteWeight w x * (spc[x])^(-σ) * ‖f i x‖ ≤ retainedTripleSetValue Z w σ f := by
  let g (p : ι × Fine) := landauSiteWeight w p.2 * (spc[p.2])^(-σ) * ‖f p.1 p.2‖
  have hBdd : BddAbove {t | ∃ j z, S.ef z ∈ Z ∧ t = g (j,z)} := by
    refine (Set.finite_range g).bddAbove.mono ?_
    rintro _ ⟨j,z,_,rfl⟩
    exact ⟨(j,z),rfl⟩
  exact le_csSup hBdd ⟨i,x,hx,rfl⟩

/-- The local current data give the actual order-minus-three layer moment. -/
theorem retainedTripleSet_current_transpose_bound (hG : G.LieInput) (hCarrier : G.carrier ≤ G.complexified)
    (Z : Set Torus) (V : Cfg) (op : RetainedTripleSetOperators hG Z)
    {εp α₁ β B θ Csum γ : ℝ} {trivial : Prop}
    (hBg : RetainedTripleSetBackground (G := G) Z V εp α₁ trivial)
    (hα : α₁ ≤ 1/32) (hRM : 8*(S.L : ℝ)^2 ≤ RM)
    (hB : 0 ≤ B) (hθ : 0 ≤ θ) (hCsum : 0 ≤ Csum) (hγ : 0 ≤ γ)
    (hOp : RetainedTripleSetOperatorBounds hG Z V op β B θ)
    (hSum : ∀ c : Bp S, (∑ y : Bp S, Real.exp (-(θ*dB S y c))) ≤ Csum)
    (K : Tensors) (ψ : Scalars) (p : Forms)
    (hData : RetainedTripleSetData (G := G) (retainedTripleSetEnlargement Z) V (K,ψ,p) β γ) :
    retainedTripleSetLayerOrderThreeNorm Z (fun _ => 1)
      (retainedTripleSetLiftTranspose hG Z op (landauDivergenceCurrent V K ψ p)) ≤
      ((N : ℝ) * (B*Real.sqrt N) * Csum * (36 + 8*(S.L : ℝ)^2*Real.exp (6*θ))) * γ := by
  let Z' := retainedTripleSetEnlargement Z
  obtain ⟨hK,_,_,hKn,hψn,hpn⟩ := hData
  have hSrc : RetainedTripleSetSourceValues Z' (fun _ => 1) K ψ p γ γ γ := by
    refine ⟨?_,?_,?_⟩
    · intro i j x hx
      exact (retainedTripleSet_holder_site_value Z' V _ (fun _ => zero_le_one) β
        (fun ij : Fin 4 × Fin 4 => K ij.1 ij.2) (i,j) x hx).trans hKn
    · intro x hx
      exact (retainedTripleSet_holder_site_value Z' V _ (fun _ => zero_le_one) β
        (fun _ : Unit => ψ) () x hx).trans hψn
    · intro i x hx
      simpa only [neg_neg,show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,Real.rpow_natCast] using
        (retainedTripleSet_value_site Z' (fun _ => 1) (-3) p i x hx).trans hpn
  have h := retainedTripleSet_lift_transpose_bound hG hCarrier Z V op hBg hα hRM hB hθ hCsum hOp
    (σ := 0) (fun c => by simpa only [sub_zero] using hSum c) (fun _ => 1)
    (retainedLinearisingWeight_one 0 le_rfl) K ψ p (fun i j x hx => (hK i j x hx).2)
    hγ hγ hγ hSrc
  exact h.trans_eq (by ring)

/-- A weighted value source contributes only its value envelope to the
transpose of the actual lift. -/
theorem retainedTripleSet_value_transpose_bound (hG : G.LieInput) (hCarrier : G.carrier ≤ G.complexified)
    (Z : Set Torus) (V : Cfg) (op : RetainedTripleSetOperators hG Z)
    {εp α₁ β B θ σ Csum M : ℝ} {trivial : Prop}
    (hBg : RetainedTripleSetBackground (G := G) Z V εp α₁ trivial)
    (hα : α₁ ≤ 1/32) (hRM : 8*(S.L : ℝ)^2 ≤ RM)
    (hB : 0 ≤ B) (hθ : 0 ≤ θ) (hCsum : 0 ≤ Csum) (hM : 0 ≤ M)
    (hOp : RetainedTripleSetOperatorBounds hG Z V op β B θ)
    (hSum : ∀ c : Bp S, (∑ y : Bp S, Real.exp (-((θ-σ)*dB S y c))) ≤ Csum)
    (w : Bp S → ℝ) (hw : landauWeightOfRate σ w) (p : Forms)
    (hp : retainedTripleSetValue (retainedTripleSetEnlargement Z) w (-3) p ≤ M) :
    retainedTripleSetLayerOrderThreeNorm Z w (retainedTripleSetLiftTranspose hG Z op p) ≤
      (4*(N : ℝ)*B*Real.sqrt N*Csum)*M := by
  let Z' := retainedTripleSetEnlargement Z
  have hSrc : RetainedTripleSetSourceValues Z' w (0 : Tensors) (0 : Scalars) p 0 0 M := by
    refine ⟨by simp,by simp,?_⟩
    intro i x hx
    simpa only [neg_neg,show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,Real.rpow_natCast] using
      (retainedTripleSet_value_site Z' w (-3) p i x hx).trans hp
  have h := retainedTripleSet_lift_transpose_bound hG hCarrier Z V op hBg hα hRM hB hθ hCsum hOp hSum
    w hw (0 : Tensors) (0 : Scalars) p (by simp) le_rfl le_rfl hM hSrc
  have hZero : landauDivergenceCurrent V (0 : Tensors) (0 : Scalars) p = p := by
    funext i x
    simp [landauDivergenceCurrent,Ds2,D0,Dbw,Dfw,Ad]
  rw [hZero] at h
  exact h.trans_eq (by ring)

/-- The weighted Hessian moment uses the same exact curl and curvature
sources as (T2), with the gradient in (T1) measured on supported forms. -/
theorem retainedTripleSet_hessian_transpose_bound (hG : G.LieInput) (hCarrier : G.carrier ≤ G.complexified)
    (Z : Set Torus) (V : Cfg) (op : RetainedTripleSetOperators hG Z)
    {εp α₁ c₆ β B θ σ δ₀ Csum : ℝ} {trivial : Prop}
    (hBg : RetainedTripleSetBackground (G := G) Z V εp α₁ trivial)
    (hε : 0 ≤ εp) (hα₀ : 0 ≤ α₁) (hα : α₁ ≤ 1/32)
    (hc₆ : 0 ≤ c₆) (hc₆s : c₆ ≤ 1/512)
    (hSmall : Real.sqrt N*εp + 10*(S.L : ℝ)^2*α₁ ≤ c₆/(S.L : ℝ)^2)
    (hRM : 8*(S.L : ℝ)^2 ≤ RM) (hRM' : 1 ≤ S.R*S.L^S.mM)
    (hB : 0 ≤ B) (hθ : 0 ≤ θ) (hσ : 0 ≤ σ) (hσδ : σ ≤ δ₀/8) (hCsum : 0 ≤ Csum)
    (hOp : RetainedTripleSetOperatorBounds hG Z V op β B θ)
    (hSum : ∀ c : Bp S, (∑ y : Bp S, Real.exp (-((θ-σ)*dB S y c))) ≤ Csum)
    (w : Bp S → ℝ) (hw : landauWeightOfRate σ w) (A : retainedTripleFineSpace hG Z) :
    let CΔ := 252*(N : ℝ)*Real.sqrt N*S.L*c₆*retainedAverageWeightLoss S δ₀
    retainedTripleSetLayerOrderThreeNorm Z w
      (retainedTripleSetLiftTranspose hG Z op (hessLin (aC S) hG (aC_ne S) V A.val)) ≤
      ((N : ℝ)*(B*Real.sqrt N)*Csum*(64 + 4*CΔ))*landauFieldNorm V w A.val := by
  intro CΔ
  let K := D1 (aC S) V A.val
  let p := piF1 hG (S.ef ⁻¹' Z) (hessOp' (aC S) hG V A.val)
  let n := landauFieldNorm V w A.val
  have hn : 0 ≤ n := landauFieldNorm_nonneg V w (fun y => (hw.1 y).le) A.val
  have hCΔ : 0 ≤ CΔ := by dsimp only [CΔ,retainedAverageWeightLoss]; positivity
  have hGrad (i j : Fin 4) (x : Fine) :
      landauSiteWeight w x * spc[x]^2 * ‖Dfw (aC S) V i (A.val j) x‖ ≤ n := by
    let d (b : Fin 4 × Fin 4) := Dfw (aC S) V b.1 (A.val b.2)
    have hNorm : landauValueNorm w (-2) d ≤ n := le_max_right _ _
    have h := (landauValue_sample_le w (-2) d (i,j) x).trans hNorm
    simpa only [neg_neg,show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,Real.rpow_natCast] using h
  have hK (i j : Fin 4) (x : Fine) : landauSiteWeight w x * spc[x]^2 * ‖K i j x‖ ≤ 2*n := by
    change landauSiteWeight w x * spc[x]^2 *
      ‖Dfw (aC S) V i (A.val j) x - Dfw (aC S) V j (A.val i) x‖ ≤ _
    refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (mul_nonneg (hw.1 _).le (sq_nonneg _))).trans ?_
    rw [mul_add,two_mul]
    exact add_le_add (hGrad i j x) (hGrad j i x)
  have hp := retainedTripleSet_curvature_value hG Z V A.val hRM' hε hα₀ hc₆ hc₆s hSmall hσ hσδ hBg w hw
  have hSrc : RetainedTripleSetSourceValues (retainedTripleSetEnlargement Z) w K (0 : Scalars) p
      (2*n) 0 (CΔ*n) := by
    refine ⟨fun i j x _ => hK i j x,by simp,?_⟩
    intro i x _
    simpa only [neg_neg,show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,Real.rpow_natCast] using
      (landauValue_sample_le w (-3) p i x).trans hp
  have h := retainedTripleSet_lift_transpose_bound hG hCarrier Z V op hBg hα hRM hB hθ hCsum hOp hSum
    w hw K 0 p (fun i j x _ => congrFun (D1_antisymm (aC S) V A.val j i) x)
    (mul_nonneg (by norm_num) hn) le_rfl (mul_nonneg hCΔ hn) hSrc
  have hC := (retainedTripleSet_hessian_sources_spec hG hCarrier Z V hBg A).2
  have hEq : retainedTripleSetLiftTranspose hG Z op (landauDivergenceCurrent V K 0 p) =
      retainedTripleSetLiftTranspose hG Z op (hessLin (aC S) hG (aC_ne S) V A.val) :=
    retainedTripleSetLiftTranspose_compress_congr hG Z op hC
  rw [hEq] at h
  exact h.trans_eq (by ring)

end

end CoreLean.WalkLocal
