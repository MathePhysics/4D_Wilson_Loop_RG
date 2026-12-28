module

public import CoreLean.ParamMonoB
public import CoreLean.ParamMonoC

@[expose] public section

/-!
# The function with parameters does not depend on the set with which it is formed, D: the map of the fixed point

For `Z' ⊆ Z` and triples with `H ν = H'(ν|_{Z'})` and `G̃ g = G̃'π_{Z'}g` (`mono_ops`), at forms supported in `Z'`:
* the canonical potentials agree in the open ball of the linearising step (`potential_mono`): the potential reads the
  linearising step through `H` only (`Vpot`), and the step restricts (`Dcan_mono`);
* the canonical linearising step is analytic in the open ball (`analyticAt_Dcan`, the germ of `tripleDcan_germ_base`);
* the maps of the fixed point agree (`fixedMap_mono`), by `quadOp_mono` and `gradient_mono`. -/

open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity SequenceOperators Transports
  Filter Topology PairConcrete ConcretePairing

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N} {hG : G.LieInput}

local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Source" => Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)
local notation "Space[" hG "," Z "]" => retainedTripleFineSpace hG Z
local notation "Rows[" Z "]" => (retainedTripleSetRows (S := S) Z → Mat)
local notation "u[" A "]" => landauValueNorm (fun _ => 1) (-1) A

omit [NeZero N] in
/-- A form supported in `Z'` is its own compression onto `Z ⊇ Z'`. -/
theorem compress_val_of_sub {Z Z' : Set Torus} (hZ : Z' ⊆ Z) (W : Space[hG,Z']) :
    (retainedTripleCompress hG Z W.val).val = W.val := by
  obtain ⟨X, hX⟩ := W.property
  show piF1 hG (S.ef ⁻¹' Z) W.val = W.val
  rw [← hX]
  funext μ x
  by_cases hx : x ∈ bondsOf (S.ef ⁻¹' Z') μ
  · have hx' : x ∈ bondsOf (S.ef ⁻¹' Z) μ := ⟨hZ hx.1, hZ hx.2⟩
    simp [piF1, Set.indicator_apply, hx, hx', piProj_idem]
  · have h0 : piProj hG (0 : Mat) = 0 := by simpa using proj_smul hG 0 (0 : Mat)
    simp [piF1, Set.indicator_apply, hx, h0]

omit [NeZero N] in
theorem compress_compress_sub {Z Z' : Set Torus} (hZ : Z' ⊆ Z) (X : Forms) :
    retainedTripleCompress hG Z' (retainedTripleCompress hG Z X).val = retainedTripleCompress hG Z' X :=
  Subtype.ext (piF1_piF1_sub (Set.preimage_mono hZ) X)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {q₀ : E} {V : E → Config N (SequenceAverages.N0 S)}
  {s s' : E → Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)}
  {β B θ γ c₄ κ κ' a₅ C₇ : ℝ}

/-- **The canonical linearising step is analytic in the open ball.** -/
theorem analyticAt_Dcan {Z : Set Torus} {opf : E → RetainedTripleSetOperators (S := S) hG Z}
    {D : E × Space[hG,Z] → Rows[Z]} (hFP : RetainedTripleSetFixedPointsAtD hG Z q₀ V s opf β B θ γ c₄ κ κ' a₅ C₇ D)
    {X₀ : Forms} (hX₀ : u[(retainedTripleCompress hG Z X₀ : Space[hG,Z]).val] < retainedLinearisingRadius S.L c₄ κ κ' B) :
    AnalyticAt ℂ (fun X => tripleDcan hG Z (V q₀) (opf q₀) (retainedLinearisingRadius S.L c₄ κ κ' B)
      (retainedTripleCompress hG Z X)) X₀ := by
  have hFP0 := hFP
  unfold RetainedTripleSetFixedPointsAtD RetainedTripleFixedPointsForAtD at hFP0
  obtain ⟨hcl, -⟩ := hFP0
  obtain ⟨hDan, -⟩ := hcl (retainedTripleCompress hG Z X₀) hX₀.le
  have hc : AnalyticAt ℂ (fun X : Forms => (q₀, retainedTripleCompress hG Z X)) X₀ :=
    analyticAt_const.prod ((retainedTripleCompress hG Z).toContinuousLinearMap.analyticAt X₀)
  exact (hDan.comp (f := fun X : Forms => (q₀, retainedTripleCompress hG Z X)) hc).congr (tripleDcan_germ_base hFP hX₀)

variable {Z Z' : Set (Tor (ellT S.L S.mT))} (hZ : Z' ⊆ Z) {op : RetainedTripleSetOperators (S := S) hG Z}
  {op' : RetainedTripleSetOperators (S := S) hG Z'} (hH : ∀ ν, (op.H ν).val = (op'.H (rowRes hZ ν)).val)
  (hgr : ∀ g, (op.green g).val = (op'.green (retainedTripleCompress hG Z' g.val)).val)
  {opf : E → RetainedTripleSetOperators (S := S) hG Z} {opf' : E → RetainedTripleSetOperators (S := S) hG Z'}
  {D : E × retainedTripleFineSpace hG Z → (retainedTripleSetRows (S := S) Z → Matrix (Fin N) (Fin N) ℂ)}
  {D' : E × retainedTripleFineSpace hG Z' → (retainedTripleSetRows (S := S) Z' → Matrix (Fin N) (Fin N) ℂ)}
  (hFP : RetainedTripleSetFixedPointsAtD hG Z q₀ V s opf β B θ γ c₄ κ κ' a₅ C₇ D)
  (hFP' : RetainedTripleSetFixedPointsAtD hG Z' q₀ V s opf' β B θ γ c₄ κ κ' a₅ C₇ D')
  (hq : opf q₀ = op) (hq' : opf' q₀ = op')

include hH hFP hFP' hq hq' in
/-- **The canonical potentials on `Z` and on `Z'` agree** at the forms supported in `Z'` in the ball of the linearising
step. -/
theorem potential_mono (J : Forms) (W : Space[hG,Z']) (hW : u[W.val] ≤ retainedLinearisingRadius S.L c₄ κ κ' B) :
    retainedTripleSetPotential hG Z (V q₀) J op
        (fun X => tripleDcan hG Z (V q₀) op (retainedLinearisingRadius S.L c₄ κ κ' B) (retainedTripleCompress hG Z X))
        W.val =
      retainedTripleSetPotential hG Z' (V q₀) J op'
        (fun X => tripleDcan hG Z' (V q₀) op' (retainedLinearisingRadius S.L c₄ κ κ' B)
          (retainedTripleCompress hG Z' X)) W.val := by
  set a₃ := retainedLinearisingRadius S.L c₄ κ κ' B
  have hWZ : (retainedTripleCompress hG Z W.val).val = W.val := compress_val_of_sub hZ W
  have hWZ' : (retainedTripleCompress hG Z' W.val).val = W.val := compress_val_of_sub subset_rfl W
  have hν : rowRes hZ (tripleDcan hG Z (V q₀) op a₃ (retainedTripleCompress hG Z W.val)) =
      tripleDcan hG Z' (V q₀) op' a₃ (retainedTripleCompress hG Z' W.val) :=
    Dcan_mono hZ hH hFP hFP' hq hq' (by rw [hWZ, hWZ']) (by rw [hWZ]; exact hW)
  have e1 : retainedTripleSetLift hG Z op (tripleDcan hG Z (V q₀) op a₃ (retainedTripleCompress hG Z W.val)) =
      retainedTripleSetLift hG Z' op' (tripleDcan hG Z' (V q₀) op' a₃ (retainedTripleCompress hG Z' W.val)) := by
    rw [lift_rowRes hZ hH, hν]
  have e2 : retainedTripleSetLift hG Z op (tripleDcan hG Z (V q₀) op a₃ (retainedTripleCompress hG Z W.val) -
        retainedTripleSetQuadratic Z (V q₀) W.val W.val) =
      retainedTripleSetLift hG Z' op' (tripleDcan hG Z' (V q₀) op' a₃ (retainedTripleCompress hG Z' W.val) -
        retainedTripleSetQuadratic Z' (V q₀) W.val W.val) := by
    rw [lift_rowRes hZ hH, ← hν, ← rowRes_quadratic hZ]
    rfl
  unfold retainedTripleSetPotential Vpot
  rw [e1, e2]

include hH hgr hFP hFP' hq hq' in
/-- **The maps of the fixed point on `Z` and on `Z'` agree** at forms supported in `Z'` in the open ball. -/
theorem fixedMap_mono {Abar f A : Space[hG,Z]} {Abar' f' A' : Space[hG,Z']} (hAbar : Abar.val = Abar'.val)
    (hf : f.val = f'.val) (hA : A.val = A'.val)
    (hball : u[(A + Abar).val] < retainedLinearisingRadius S.L c₄ κ κ' B) :
    (tripleFixedMapCan hG Z (V q₀) (s q₀) op (retainedLinearisingRadius S.L c₄ κ κ' B) Abar f A).val =
      (tripleFixedMapCan hG Z' (V q₀) (s q₀) op' (retainedLinearisingRadius S.L c₄ κ κ' B) Abar' f' A').val := by
  set a₃ := retainedLinearisingRadius S.L c₄ κ κ' B
  set J := retainedTripleSource (V q₀) (s q₀)
  have hsum : (A + Abar).val = (A' + Abar').val := by
    rw [Submodule.coe_add, Submodule.coe_add, hA, hAbar]
  -- the quadratic term
  have hQ : (op.green (retainedTripleCompress hG Z (retainedTripleSetQuadraticOperator hG Z (V q₀) J op
      Abar.val))).val = (op'.green (retainedTripleCompress hG Z' (retainedTripleSetQuadraticOperator hG Z' (V q₀) J op'
      Abar'.val))).val := by
    rw [hgr, compress_compress_sub hZ, quadOp_mono hZ hH, hAbar]
  -- the gradient term
  have hball' : u[(A' + Abar').val] < a₃ := by rw [← hsum]; exact hball
  have hcont : Continuous fun W : Space[hG,Z'] => u[W.val] :=
    (continuous_landauValueNorm (fun _ => 1) (-1)).comp continuous_subtype_val
  have hEq : ∀ᶠ W : Space[hG,Z'] in 𝓝 (A' + Abar'),
      retainedTripleSetPotential hG Z (V q₀) J op
        (fun X => tripleDcan hG Z (V q₀) op a₃ (retainedTripleCompress hG Z X)) W.val =
      retainedTripleSetPotential hG Z' (V q₀) J op'
        (fun X => tripleDcan hG Z' (V q₀) op' a₃ (retainedTripleCompress hG Z' X)) W.val := by
    filter_upwards [hcont.continuousAt.eventually (gt_mem_nhds hball')] with W hW
    exact potential_mono hZ hH hFP hFP' hq hq' J W hW.le
  have hAZ : (retainedTripleCompress hG Z (A + Abar).val).val = (A + Abar).val := by
    obtain ⟨X, hX⟩ := (A + Abar).property
    show piF1 hG (S.ef ⁻¹' Z) (A + Abar).val = (A + Abar).val
    rw [← hX, piF1_idem]
  have hAZ' : (retainedTripleCompress hG Z' (A' + Abar').val).val = (A' + Abar').val := by
    obtain ⟨X, hX⟩ := (A' + Abar').property
    show piF1 hG (S.ef ⁻¹' Z') (A' + Abar').val = (A' + Abar').val
    rw [← hX, piF1_idem]
  have hDan := analyticAt_Dcan hFP (X₀ := (A + Abar).val) (by rw [hAZ]; exact hball)
  have hDan' := analyticAt_Dcan hFP' (X₀ := (A' + Abar').val) (by rw [hAZ']; exact hball')
  rw [hq] at hDan
  rw [hq'] at hDan'
  have hgrad := gradient_mono hZ (V q₀) J op op' _ _ (A + Abar) (A' + Abar') hsum hEq hDan hDan'
  have hGr : (op.green (retainedTripleSetGradient hG Z (V q₀) J op
      (fun X => tripleDcan hG Z (V q₀) op a₃ (retainedTripleCompress hG Z X)) (A + Abar))).val =
      (op'.green (retainedTripleSetGradient hG Z' (V q₀) J op'
        (fun X => tripleDcan hG Z' (V q₀) op' a₃ (retainedTripleCompress hG Z' X)) (A' + Abar'))).val := by
    rw [hgr, hgrad]
  unfold tripleFixedMapCan
  simp only [Submodule.coe_sub, Submodule.coe_add, Submodule.coe_neg]
  rw [hf, hQ, hGr]

end WalkFamilies
end CoreLean
