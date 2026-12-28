module

public import CoreLean.SupW19

@[expose] public section

/-! # (W2) of `fac·G'^T_ω𝒟'`: locality, holomorphy, covariance

BALABAN_CORE.tex, l. 9917 ("(W2)" in the proof of `lem:sup-walks`, from that of `lem:scalar-walk-expansion`). The
transposed walk term reads the configuration on the fifth enlargements of the cubes of the walk
(`scalar_dirichlet_walk_transpose_local_on_cubes`) and its argument through `h_□𝒟'`, which reads the bonds of `□̃⁵`
(`cutoff_bonds_tcube`, `Dd_local_at`): `supT_local`. It is holomorphic wherever the walk term is (`walkT_analyticAt`), and
so are the differences (`diffSel_move_analyticAt`): `supT_holo`. It is covariant (`walkT_cov_complex`), and so are the
differences (`diffSel_cov`): `supT_cov`. -/

namespace CoreLean.WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SFBounds SmallFieldDecay SmallFieldBlocks
  CompressedInverse SFAnalytic
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

omit [NeZero N] in
/-- **`h_□𝒟'f` reads the configuration on the bonds of `□̃⁵`.** -/
lemma cutoff_diffSel_local {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) (hM₃ : 3 ≤ S.mM)
    (q : Cube S hM hR) (U U' : Config N (SequenceAverages.N0 S)) (𝒟' : Option (Bool × Fin 4)) (f : Fine → Mat)
    (hUV : ∀ μ x, x ∈ tcube S q.1 (cubeC hM hR (q := q)) 5 →
      x + unit _ μ ∈ tcube S q.1 (cubeC hM hR (q := q)) 5 → U μ x = U' μ x) :
    hCDir (N := N) S hM hR hD q (diffSel U 𝒟' f) = hCDir (N := N) S hM hR hD q (diffSel U' 𝒟' f) := by
  funext x
  change (hWDir S hM hR hD q x : ℂ) • diffSel U 𝒟' f x = (hWDir S hM hR hD q x : ℂ) • diffSel U' 𝒟' f x
  by_cases h0 : hWDir S hM hR hD q x = 0
  · rw [h0, Complex.ofReal_zero, zero_smul, zero_smul]
  · congr 1
    rcases 𝒟' with _ | ⟨b', μ⟩
    · rfl
    · rw [diffSel_some, diffSel_some]
      have hx := cutoff_bonds_tcube hM hR hD hM₃ q h0 (p := x) (by rw [dinf_self'' S]; omega)
      have hxp := cutoff_bonds_tcube hM hR hD hM₃ q h0 (dinf_add_unit x μ)
      have hxm := cutoff_bonds_tcube hM hR hD hM₃ q h0 (dinf_sub_unit x μ)
      exact Dd_local_at (!b') U U' μ f x (hUV μ x hx hxp)
        (hUV μ (x - unit _ μ) hxm (by rw [sub_add_cancel]; exact hx))

variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)

/-- **(W2) locality of `fac·G'^T_ω𝒟'`**: it depends on the quadruple on `X(ω)` only. -/
theorem supT_local {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (SFBounds.WideDom S (S.ef ⁻¹' ΩD))] (hM₃ : 3 ≤ S.mM)
    (hm : 2 ≤ m') (he : 2 ≤ e) (hR₀ : 21 * S.L ≤ S.L ^ (e - m')) (RW : ℕ) (𝒟' : Option (Bool × Fin 4))
    (q : Cube S hM hR) (l : List (Cube S hM hR)) (hq) (hc) (Φ Φ' : Quad S N)
    (h : Φ.EqOn Φ' (scalarWalkRev hD RW Fact.out q l hq hc).X) :
    LinearMap.toContinuousLinearMap (supFac S 𝒟' • (scalarDirichletWalkTLinear hM hR hme heM hD Φ.U q l *
      diffSel Φ.U 𝒟')) =
    LinearMap.toContinuousLinearMap (supFac S 𝒟' • (scalarDirichletWalkTLinear hM hR hme heM hD Φ'.U q l *
      diffSel Φ'.U 𝒟')) := by
  have hUV : ∀ z ∈ q :: l, ∀ μ x, x ∈ tcube S z.1 (cubeC hM hR (q := z)) 5 →
      x + unit _ μ ∈ tcube S z.1 (cubeC hM hR (q := z)) 5 → Φ.U μ x = Φ'.U μ x := fun z hz μ x h1 h2 =>
    (h.2.1 μ x (tcube5_sub_Xrev q l hq hc hz h1) (tcube5_sub_Xrev q l hq hc hz h2)).1
  have hW : scalarDirichletWalkT hM hR hme heM hD Φ.U q l = scalarDirichletWalkT hM hR hme heM hD Φ'.U q l :=
    scalar_dirichlet_walk_transpose_local_on_cubes hM hR hme heM hD Φ.U Φ'.U hM₃ hm he hR₀ Fact.out q l hUV
  refine ContinuousLinearMap.ext fun f => ?_
  have hC := cutoff_diffSel_local hD hM₃ q Φ.U Φ'.U 𝒟' f (hUV q List.mem_cons_self)
  simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.smul_apply, mul_apply_eq_comp]
  rw [scalar_dirichlet_walkT_linear_apply, hW, ← scalar_dirichlet_walkT_linear_apply,
    walkT_congr_input hme heM hD Φ'.U q l hC]

/-- **(W2) holomorphy of `fac·G'^T_ω𝒟'`** along `w ↦ Quad.move U (v + φw)`, wherever `a₀²G'_ω` is holomorphic along
it. -/
theorem supT_holo {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) (𝒟' : Option (Bool × Fin 4))
    (q : Cube S hM hR) (l : List (Cube S hM hR)) (U : Config N (SequenceAverages.N0 S))
    (v : Form1 N (SequenceAverages.N0 S) × Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) ×
      Form1 N (SequenceAverages.N0 S))
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]
    (φ : W →L[ℂ] (Form1 N (SequenceAverages.N0 S) × Form2 N (SequenceAverages.N0 S) ×
      Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)))
    (h : AnalyticAt ℂ (fun w => LinearMap.toContinuousLinearMap
      (((SequenceAverages.a0 S : ℝ) : ℂ) ^ 2 • WalksG.walkTerm
        (DeltaS S.toDomSeq (Quad.move U (v + φ w)).U (Wf S (Quad.move U (v + φ w)).U)) (hCDir (N := N) S hM hR hD)
        (fun r => cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD r))
          (scalarCubeOp hM hR hme heM hD (Quad.move U (v + φ w)).U r)) q l)) 0) :
    AnalyticAt ℂ (fun w => LinearMap.toContinuousLinearMap (supFac S 𝒟' •
      (scalarDirichletWalkTLinear hM hR hme heM hD (Quad.move U (v + φ w)).U q l *
        diffSel (Quad.move U (v + φ w)).U 𝒟'))) 0 := by
  let a0c : ℂ := ((SequenceAverages.a0 S : ℝ) : ℂ)
  have ha : a0c ≠ 0 := Complex.ofReal_ne_zero.2 (a0_pos S).ne'
  have h1 : AnalyticAt ℂ (fun w => eclm (WalksG.walkTerm
      (DeltaS S.toDomSeq (Quad.move U (v + φ w)).U (Wf S (Quad.move U (v + φ w)).U)) (hCDir (N := N) S hM hR hD)
      (fun r => cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD r))
        (scalarCubeOp hM hR hme heM hD (Quad.move U (v + φ w)).U r)) q l)) 0 := by
    refine (h.const_smul (c := (a0c ^ 2)⁻¹)).congr (Filter.Eventually.of_forall fun w => ?_)
    ext f : 1
    simp only [Pi.smul_apply, ContinuousLinearMap.smul_apply, LinearMap.coe_toContinuousLinearMap',
      LinearMap.smul_apply, eclm_apply, smul_smul, a0c, inv_mul_cancel₀ (pow_ne_zero 2 ha), one_smul]
  have h2 := walkT_analyticAt hM hR hme heM hD (fun w => (Quad.move U (v + φ w)).U) 0 q l h1
  have h3 := diffSel_move_analyticAt U v φ 𝒟'
  refine ((h2.mul h3).const_smul (c := supFac S 𝒟')).congr (Filter.Eventually.of_forall fun w => ?_)
  ext f : 1
  simp only [Pi.mul_apply, Pi.smul_apply, ContinuousLinearMap.mul_apply, ContinuousLinearMap.smul_apply,
    LinearMap.coe_toContinuousLinearMap', eclm_apply, LinearMap.smul_apply, Module.End.mul_apply]

/-- **(W2) covariance of `fac·G'^T_ω𝒟'` under complex gauge transformations**, given the cone conditions at the
configuration and at its transform near the cubes of the walk. -/
theorem supT_cov {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
    (U : Config N (SequenceAverages.N0 S)) (u : Fine → (Matrix (Fin N) (Fin N) ℂ)ˣ) (hM₃ : 3 ≤ S.mM)
    (he : 2 ≤ e)
    (hn2 : ∀ l, 4 * SequenceAverages.hS S + 2 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l)
    (q : Cube S hM hR) (l : List (Cube S hM hR)) (hIn : ∀ z ∈ q :: l, (toDomainsDirichlet S hM hR hD).InD z)
    (hcone : ∀ z ∈ q :: l, ConeHyp (hM := hM) (hR := hR) z U ∧ ConeHyp (hM := hM) (hR := hR) z (U.gauge u))
    (𝒟' : Option (Bool × Fin 4)) (f : Fine → Mat) :
    LinearMap.toContinuousLinearMap (supFac S 𝒟' • (scalarDirichletWalkTLinear hM hR hme heM hD (U.gauge u) q l *
      diffSel (U.gauge u) 𝒟')) ((sourceKind (N := N) (S := S)).act u f) =
    (sourceKind (N := N) (S := S)).act u (LinearMap.toContinuousLinearMap (supFac S 𝒟' •
      (scalarDirichletWalkTLinear hM hR hme heM hD U q l * diffSel U 𝒟')) f) := by
  have h := LinearMap.congr_fun (walkT_cov_complex hme heM hD U u hM₃ he hn2 q l hIn hcone) (diffSel U 𝒟' f)
  rw [mul_apply_eq_comp, mul_apply_eq_comp] at h
  have hk : ∀ g, (sourceKind (N := N) (S := S)).act u g = SFCov.AdL0 S u g := fun _ => rfl
  have hD' : diffSel (U.gauge u) 𝒟' (SFCov.AdL0 S u f) = SFCov.AdL0 S u (diffSel U 𝒟' f) := diffSel_cov U u 𝒟' f
  rw [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_toContinuousLinearMap', LinearMap.smul_apply,
    LinearMap.smul_apply, Module.End.mul_apply, Module.End.mul_apply, hk, hk, hD', h, map_smul]

end CoreLean.WalkFamilies
