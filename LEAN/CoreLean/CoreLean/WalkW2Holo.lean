module

public import CoreLean.WalkW2Local
public import CoreLean.WalkHoloRel
public import CoreLean.WalkScalarDirichletHolomorphy
public import CoreLean.LocalUnitsCommInputs
public import Mathlib.Analysis.CStarAlgebra.ContinuousMap

@[expose] public section

/-! # (W2) holomorphy of the walk terms of `G′`

BALABAN_CORE.tex, l. 9820–9826. The walk terms are holomorphic in relative exponential coordinates about a configuration
small on their cubes (`scalar_dirichlet_walk_analyticAt_relative`), a statement whose constants are chosen after the
space of parameters. We use one space of parameters for all sequences and all directions, the bounded sequences of
matrices `ℕ →ᵇ Mat`: the `1`-forms of every lattice embed into it linearly with a linear left inverse
(`univEmb`, `univProj`), so holomorphy on it gives holomorphy on the `1`-forms (`analyticAt_of_univ`). With the projection
onto `𝔤^c` (`exists_lieC_proj`) this is the hypothesis of `holo_of_relative_proj`, which gives holomorphy along the
moved quadruples of (W2). -/

open scoped Matrix.Norms.L2Operator BoundedContinuousFunction

noncomputable section

namespace CoreLean.WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SFBounds SmallFieldDecay
  CompressedInverse AverageHolo

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

section univ

variable {n : ℕ} [NeZero n]

/-- An enumeration of the bonds. -/
def bondIdx : Fin 4 × Site n ≃ Fin (Fintype.card (Fin 4 × Site n)) := Fintype.equivFin _

/-- **The projection** of a bounded sequence of matrices onto the `1`-forms. -/
def univProj : (ℕ →ᵇ Mat) →L[ℂ] (Fin 4 → Site n → Mat) :=
  ContinuousLinearMap.pi fun μ => ContinuousLinearMap.pi fun x =>
    BoundedContinuousFunction.evalCLM ℂ ((bondIdx (n := n) (μ, x) : ℕ))

/-- The sequence of the entries of a `1`-form, `0` after the last bond. -/
def univEmbFun (B : Fin 4 → Site n → Mat) : ℕ → Mat := fun i =>
  if h : i < Fintype.card (Fin 4 × Site n) then
    (fun p : Fin 4 × Site n => B p.1 p.2) ((bondIdx (n := n)).symm ⟨i, h⟩) else 0

lemma norm_univEmbFun_le (B : Fin 4 → Site n → Mat) (i : ℕ) :
    ‖univEmbFun B i‖ ≤ ∑ p : Fin 4 × Site n, ‖B p.1 p.2‖ := by
  unfold univEmbFun
  split_ifs with h
  · exact Finset.single_le_sum (f := fun p : Fin 4 × Site n => ‖B p.1 p.2‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ _)
  · rw [norm_zero]; exact Finset.sum_nonneg fun _ _ => norm_nonneg _

/-- **The embedding** of the `1`-forms into the bounded sequences of matrices. -/
def univEmb (B : Fin 4 → Site n → Mat) : ℕ →ᵇ Mat :=
  BoundedContinuousFunction.mkOfDiscrete (univEmbFun B) (2 * ∑ p : Fin 4 × Site n, ‖B p.1 p.2‖) fun i j => by
    rw [dist_eq_norm]
    have h1 := norm_univEmbFun_le B i
    have h2 := norm_univEmbFun_le B j
    calc ‖univEmbFun B i - univEmbFun B j‖ ≤ ‖univEmbFun B i‖ + ‖univEmbFun B j‖ := norm_sub_le _ _
      _ ≤ _ := by linarith

/-- The embedding is linear. -/
def univEmbL : (Fin 4 → Site n → Mat) →ₗ[ℂ] (ℕ →ᵇ Mat) where
  toFun := univEmb
  map_add' B B' := by
    ext i : 1
    show univEmbFun (B + B') i = univEmbFun B i + univEmbFun B' i
    unfold univEmbFun
    split_ifs <;> simp
  map_smul' c B := by
    ext i : 1
    show univEmbFun (c • B) i = c • univEmbFun B i
    unfold univEmbFun
    split_ifs <;> simp

/-- **`univProj ∘ univEmb = id`.** -/
lemma univProj_univEmb (B : Fin 4 → Site n → Mat) : univProj (univEmb B) = B := by
  funext μ x
  have hlt : ((bondIdx (n := n) (μ, x) : Fin _) : ℕ) < Fintype.card (Fin 4 × Site n) := (bondIdx (μ, x)).2
  show univEmbFun B ((bondIdx (n := n) (μ, x) : Fin _) : ℕ) = B μ x
  simp only [univEmbFun, dif_pos hlt, Fin.eta, Equiv.symm_apply_apply]

/-- **Holomorphy on the `1`-forms from holomorphy on the bounded sequences.** -/
theorem analyticAt_of_univ {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
    (Fn : (Fin 4 → Site n → Mat) → E₂) (h : AnalyticAt ℂ (fun p : ℕ →ᵇ Mat => Fn (univProj p)) 0) :
    AnalyticAt ℂ Fn 0 := by
  let emb : (Fin 4 → Site n → Mat) →L[ℂ] (ℕ →ᵇ Mat) := LinearMap.toContinuousLinearMap (univEmbL (n := n))
  have he0 : emb 0 = 0 := map_zero emb
  have hc := AnalyticAt.comp (g := fun p : ℕ →ᵇ Mat => Fn (univProj p)) (f := emb) (x := 0)
    (by rw [he0]; exact h) (emb.analyticAt 0)
  refine hc.congr (Filter.Eventually.of_forall fun B => ?_)
  show Fn (univProj (univEmb B)) = Fn B
  rw [univProj_univEmb]

end univ

variable [NeZero N]

/-- **(W2) holomorphy of the walk terms of `G′`** along the moved quadruples, at a quadruple admissible on the set of
the walk. -/
theorem walk_holo (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (R : SeqDom) :
    ∃ m₀ : ℕ, 2 ≤ m₀ ∧ ∃ a : ℝ, 0 < a ∧
      ∀ S : SeqDom, S.L = R.L → ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
        {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM), 3 ≤ S.mM → 2 ≤ e → m₀ ≤ m' →
        21 * R.L ≤ S.L ^ (e - m') →
        ∀ {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (SFBounds.WideDom S (S.ef ⁻¹' ΩD))] (cw : ℝ), 0 < cw →
          2 * cw ≤ 1 / 32 → 18 * (S.L : ℝ) ^ 2 * (2 * cw) ≤ a →
        ∀ (RW : ℕ) (q : Cube S hM hR) (l : List (Cube S hM hR)) (hq) (hc)
          (U : Config N (SequenceAverages.N0 S))
          (v : Form1 N (SequenceAverages.N0 S) × Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) ×
            Form1 N (SequenceAverages.N0 S))
          {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]
          (φ : W →L[ℂ] (Form1 N (SequenceAverages.N0 S) × Form2 N (SequenceAverages.N0 S) ×
            Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S))),
          (∀ w, LieCQuad G (v + φ w)) →
          Admissible hD RW (Qw (hM := hM) (hR := hR) (N := N) G cw)
            (scalarWalk hD RW Fact.out q l hq hc).X (Quad.move U v) →
          let a0c : ℂ := ((SequenceAverages.a0 S : ℝ) : ℂ)
          let Gl := fun (V : Config N (SequenceAverages.N0 S)) r =>
            cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD r)) (scalarCubeOp hM hR hme heM hD V r)
          let Δ := fun V : Config N (SequenceAverages.N0 S) => DeltaS S.toDomSeq V (SFBounds.Wf S V)
          AnalyticAt ℂ (fun w => LinearMap.toContinuousLinearMap
            (a0c ^ 2 • WalksG.walkTerm (Δ (Quad.move U (v + φ w)).U) (hCDir (N := N) S hM hR hD)
              (Gl (Quad.move U (v + φ w)).U) q l)) 0 := by
  obtain ⟨Pr, hPrC, hPr⟩ := exists_lieC_proj (N := N) hG
  obtain ⟨m₀, hm₀, a, ha, hRel⟩ :=
    scalar_dirichlet_walk_analyticAt_relative (E := ℕ →ᵇ Matrix (Fin N) (Fin N) ℂ) G hGc hG hconn R.L
      R.three_le_L
  refine ⟨m₀, hm₀, a, ha, ?_⟩
  intro S hSL hM hR e m' hme heM hM₃ he hm hRe ΩD hD hWD cw hcw h132 haw RW q l hq hc U v W _ _ φ hφ hΦ a0c Gl Δ
  let B₀ : Form1 N (SequenceAverages.N0 S) := a0c • v.1
  let φ1 : W →L[ℂ] Form1 N (SequenceAverages.N0 S) :=
    a0c • ((ContinuousLinearMap.fst ℂ _ _).comp φ)
  have hv1 : ∀ μ x, v.1 μ x ∈ G.lieC := by
    have h0 := hφ 0
    rw [map_zero, add_zero] at h0
    exact h0.1
  have hB₀ : ∀ μ x, B₀ μ x ∈ G.lieC := fun μ x =>
    (GaugeGroup.lieCSubmodule hG).smul_mem a0c (hv1 μ x)
  have hφ1 : ∀ w μ x, φ1 w μ x ∈ G.lieC := fun w μ x => by
    have h1 := (hφ w).1 μ x
    have e1 : (φ w).1 μ x = (v + φ w).1 μ x - v.1 μ x := by simp
    show a0c • (φ w).1 μ x ∈ G.lieC
    rw [e1]
    exact (GaugeGroup.lieCSubmodule hG).smul_mem a0c ((GaugeGroup.lieCSubmodule hG).sub_mem h1 (hv1 μ x))
  let F := fun V : Config N (SequenceAverages.N0 S) => LinearMap.toContinuousLinearMap
    (a0c ^ 2 • WalksG.walkTerm (Δ V) (hCDir (N := N) S hM hR hD) (Gl V) q l)
  have hmove : ∀ w, (Quad.move U (v + φ w)).U = moveC U (B₀ + φ1 w) := fun w => by
    show moveC U (a0c • (v + φ w).1) = moveC U (a0c • v.1 + a0c • (φ w).1)
    rw [Prod.fst_add, smul_add]
  -- the base configuration is small on the cubes of the walk
  have hsmall : ∀ z ∈ q :: l, (toDomainsDirichlet S hM hR hD).InD z →
      SmallOn G S z.1 (tcube S z.1 (cubeC (S := S) hM hR (q := z)) 5) (moveC U B₀) cw cw := by
    intro z hz hzD
    have hX : enl z (0 + 9) ⊆ (scalarWalk hD RW Fact.out q l hq hc).X := by
      intro x hx
      simp only [RWalk.X, Set.mem_iUnion]
      exact ⟨(z, 0), List.mem_map_of_mem (f := fun c => (c, 0)) hz, hx⟩
    have hQ := hΦ z 0 hzD (Nat.zero_le _) hX
    simp only [Qw, if_pos rfl] at hQ
    obtain ⟨α, α₁, hα, hα₁, hlt, hsm⟩ := hQ
    have hsm' : smallCfg G z.1 (enl z 9) (moveC U B₀) cw cw :=
      smallCfg_mono_ab (by linarith) (by linarith) hsm
    refine SmallOn.mono (fun x hx => ?_) (smallOn_of_smallCfg hsm')
    have := sM_pos (S := S) z.1
    have h5 : dist (S.ef x) (cubeC hM hR (q := z)) ≤ (((5 : ℕ) : ℝ) + 1) * sM S z.1 := hx
    show dist (S.ef x) (cubeC hM hR (q := z)) ≤ (((9 : ℕ) : ℝ) + 1) * sM S z.1
    push_cast at h5 ⊢
    linarith
  -- holomorphy in relative coordinates on the `1`-forms
  have hrel : AnalyticAt ℂ (fun B : Form1 N (SequenceAverages.N0 S) =>
      F (fun μ x => expU (Complex.I • Pr (B μ x)) * moveC U B₀ μ x)) 0 := by
    apply analyticAt_of_univ
    let A : (ℕ →ᵇ Mat) → Form1 N (SequenceAverages.N0 S) := fun p μ x => Pr (univProj p μ x)
    have hA0 : A 0 = 0 := by
      funext μ x
      simp [A]
    have hAan : ∀ μ x, AnalyticAt ℂ (fun p => A p μ x) 0 := fun μ x =>
      (Pr.comp ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Site (SequenceAverages.N0 S) => Mat) x).comp
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => Site (SequenceAverages.N0 S) → Mat) μ).comp
          univProj))).analyticAt 0
    have hAc : ∀ p μ x, A p μ x ∈ G.lieC := fun p μ x => hPrC _
    have h := hRel S hSL hM hR hme heM hM₃ he hm hRe hD Fact.out (moveC U B₀) A 0 hA0 hAan hAc
      cw cw hcw.le hcw.le (by linarith) (by linarith) q l hsmall
    refine (h.const_smul (c := a0c ^ 2)).congr (Filter.Eventually.of_forall fun p => ?_)
    ext f : 1
    simp only [ContinuousLinearMap.smul_apply, SFAnalytic.eclm_apply, F, LinearMap.coe_toContinuousLinearMap',
      LinearMap.smul_apply]
    rfl
  refine (holo_of_relative_proj hG F U B₀ hB₀ Pr hPr hrel φ1 hφ1).congr
    (Filter.Eventually.of_forall fun w => ?_)
  show F (moveC U (B₀ + φ1 w)) = F (Quad.move U (v + φ w)).U
  rw [hmove w]

end CoreLean.WalkFamilies
