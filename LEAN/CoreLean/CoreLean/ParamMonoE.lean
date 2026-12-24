module

public import CoreLean.ParamMonoD

@[expose] public section

/-!
# The function with parameters does not depend on the set with which it is formed, E: the fixed point and the solution

For `Z' ⊆ Z` and triples with `H ν = H'(ν|_{Z'})`, `H₀ν = H₀'(ν|_{Z'})`, `G̃ g = G̃'π_{Z'}g` (`mono_ops`):
* `tripleFcan_spec`: the canonical fixed point is a fixed point of the map in the ball `‖A‖ ≤ a₅`;
* `Fcan_mono`: the fixed point on `Z` is `-f + G̃(…) - G̃(…)`, supported in `Z'`; as a form on `Z'` it is a fixed point of
  the map on `Z'` in the ball (`fixedMap_mono`), hence the fixed point on `Z'` (`tripleFcan_eq_of`);
* `solCan_mono`: the reconstructed solutions `A - H D(A)` agree (`Dcan_mono`). -/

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
local notation "Space[" hG "," Z "]" => retainedTripleFineSpace hG Z
local notation "Rows[" Z "]" => (retainedTripleSetRows (S := S) Z → Mat)
local notation "u[" A "]" => landauValueNorm (fun _ => 1) (-1) A

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {q₀ : E} {V : E → Config N (SequenceAverages.N0 S)}
  {s : E → Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)}
  {β B θ γ c₄ κ κ' a₅ C₇ : ℝ}

variable {Z Z' : Set (Tor (ellT S.L S.mT))} (hZ : Z' ⊆ Z) {op : RetainedTripleSetOperators (S := S) hG Z}
  {op' : RetainedTripleSetOperators (S := S) hG Z'} (hH : ∀ ν, (op.H ν).val = (op'.H (rowRes hZ ν)).val)
  (hH₀ : ∀ ν, (op.H₀ ν).val = (op'.H₀ (rowRes hZ ν)).val)
  (hgr : ∀ g, (op.green g).val = (op'.green (retainedTripleCompress hG Z' g.val)).val)
  {opf : E → RetainedTripleSetOperators (S := S) hG Z} {opf' : E → RetainedTripleSetOperators (S := S) hG Z'}
  {D : E × retainedTripleFineSpace hG Z → (retainedTripleSetRows (S := S) Z → Matrix (Fin N) (Fin N) ℂ)}
  {D' : E × retainedTripleFineSpace hG Z' → (retainedTripleSetRows (S := S) Z' → Matrix (Fin N) (Fin N) ℂ)}
  (hFP : RetainedTripleSetFixedPointsAtD hG Z q₀ V s opf β B θ γ c₄ κ κ' a₅ C₇ D)
  (hFP' : RetainedTripleSetFixedPointsAtD hG Z' q₀ V s opf' β B θ γ c₄ κ κ' a₅ C₇ D')
  (hq : opf q₀ = op) (hq' : opf' q₀ = op')

include hH hgr hFP hFP' hq hq' in
/-- **The fixed points on `Z` and on `Z'` agree.** -/
theorem Fcan_mono (ha₅ : 0 < a₅) (h4 : 4 * a₅ ≤ retainedLinearisingRadius S.L c₄ κ κ' B)
    {Abar f : Space[hG,Z]} {Abar' f' : Space[hG,Z']} (hAbar : Abar.val = Abar'.val) (hf : f.val = f'.val)
    (hAb : landauFieldNorm (V q₀) (fun _ => 1) Abar.val ≤ a₅)
    (hfb : landauFieldNorm (V q₀) (fun _ => 1) f.val ≤ a₅ / 4) :
    (tripleFcan hG Z (V q₀) (s q₀) op (retainedLinearisingRadius S.L c₄ κ κ' B) a₅ Abar f).val =
      (tripleFcan hG Z' (V q₀) (s q₀) op' (retainedLinearisingRadius S.L c₄ κ κ' B) a₅ Abar' f').val := by
  set a₃ := retainedLinearisingRadius S.L c₄ κ κ' B
  obtain ⟨hFb, hFfix, -⟩ := tripleFcan_spec hFP ha₅ h4 hAb hfb
  rw [hq] at hFb hFfix
  set F := tripleFcan hG Z (V q₀) (s q₀) op a₃ a₅ Abar f
  -- `F` is supported in `Z'`
  have hmem : F.val ∈ retainedTripleFineSpace hG Z' := by
    have e : F.val = (-f' + op'.green (retainedTripleCompress hG Z' (retainedTripleCompress hG Z
          (retainedTripleSetQuadraticOperator hG Z (V q₀) (retainedTripleSource (V q₀) (s q₀)) op Abar.val)).val) -
        op'.green (retainedTripleCompress hG Z' (retainedTripleSetGradient hG Z (V q₀)
          (retainedTripleSource (V q₀) (s q₀)) op
          (fun X => tripleDcan hG Z (V q₀) op a₃ (retainedTripleCompress hG Z X)) (F + Abar)).val)).val := by
      conv_lhs => rw [← hFfix]
      unfold tripleFixedMapCan
      simp only [Submodule.coe_sub, Submodule.coe_add, Submodule.coe_neg]
      rw [hf, hgr, hgr]
    rw [e]
    exact Submodule.coe_mem _
  set F' : Space[hG,Z'] := ⟨F.val, hmem⟩
  have hball : u[(F + Abar).val] < a₃ := by
    have h1 := u_le_landauFieldNorm (V q₀) (F.val + Abar.val)
    have h2 := landauFieldNorm_add_le (V q₀) (fun _ => 1) (fun _ => zero_le_one) F.val Abar.val
    show u[F.val + Abar.val] < a₃
    linarith only [h1, h2, hFb, hAb, h4, ha₅]
  have hfix' : tripleFixedMapCan hG Z' (V q₀) (s q₀) op' a₃ Abar' f' F' = F' := by
    apply Subtype.ext
    rw [← fixedMap_mono hZ hH hgr hFP hFP' hq hq' hAbar hf rfl hball, hFfix]
  have hAb' : landauFieldNorm (V q₀) (fun _ => 1) Abar'.val ≤ a₅ := by rw [← hAbar]; exact hAb
  have hfb' : landauFieldNorm (V q₀) (fun _ => 1) f'.val ≤ a₅ / 4 := by rw [← hf]; exact hfb
  have hcan := tripleFcan_eq_of hFP' ha₅ h4 hAb' hfb' F' hFb (by rw [hq']; exact hfix')
  rw [hq'] at hcan
  rw [hcan]

include hH hH₀ hgr hFP hFP' hq hq' in
/-- **The reconstructed solutions on `Z` and on `Z'` agree.** -/
theorem solCan_mono (ha₅ : 0 < a₅) (h4 : 4 * a₅ ≤ retainedLinearisingRadius S.L c₄ κ κ' B)
    (ν : Rows[Z]) {f : Space[hG,Z]} {f' : Space[hG,Z']} (hf : f.val = f'.val)
    (hνb : landauFieldNorm (V q₀) (fun _ => 1) (op.H₀ ν).val ≤ a₅)
    (hfb : landauFieldNorm (V q₀) (fun _ => 1) f.val ≤ a₅ / 4) :
    (tripleSolCan hG Z (V q₀) (s q₀) op (retainedLinearisingRadius S.L c₄ κ κ' B) a₅ ν f).val =
      (tripleSolCan hG Z' (V q₀) (s q₀) op' (retainedLinearisingRadius S.L c₄ κ κ' B) a₅ (rowRes hZ ν) f').val := by
  set a₃ := retainedLinearisingRadius S.L c₄ κ κ' B
  have hB : (op.H₀ ν).val = (op'.H₀ (rowRes hZ ν)).val := hH₀ ν
  have hF := Fcan_mono hZ hH hgr hFP hFP' hq hq' ha₅ h4 hB hf hνb hfb
  set A := tripleFcan hG Z (V q₀) (s q₀) op a₃ a₅ (op.H₀ ν) f + op.H₀ ν
  set A' := tripleFcan hG Z' (V q₀) (s q₀) op' a₃ a₅ (op'.H₀ (rowRes hZ ν)) f' + op'.H₀ (rowRes hZ ν)
  have hAA : A.val = A'.val := by
    simp only [A, A', Submodule.coe_add]
    rw [hF, hB]
  obtain ⟨hFb, -, -⟩ := tripleFcan_spec hFP ha₅ h4 hνb hfb
  rw [hq] at hFb
  have hAball : u[A.val] ≤ a₃ := by
    have h1 := u_le_landauFieldNorm (V q₀) A.val
    have h2 := landauFieldNorm_add_le (V q₀) (fun _ => 1) (fun _ => zero_le_one)
      (tripleFcan hG Z (V q₀) (s q₀) op a₃ a₅ (op.H₀ ν) f).val (op.H₀ ν).val
    show u[A.val] ≤ a₃
    have : A.val = (tripleFcan hG Z (V q₀) (s q₀) op a₃ a₅ (op.H₀ ν) f).val + (op.H₀ ν).val := rfl
    rw [this] at h1 ⊢
    linarith only [h1, h2, hFb, hνb, h4, ha₅]
  have hAZ : (retainedTripleCompress hG Z A.val).val = A.val := by
    obtain ⟨X, hX⟩ := A.property
    show piF1 hG (S.ef ⁻¹' Z) A.val = A.val
    rw [← hX, piF1_idem]
  have hAZ' : (retainedTripleCompress hG Z' A'.val).val = A'.val := by
    obtain ⟨X, hX⟩ := A'.property
    show piF1 hG (S.ef ⁻¹' Z') A'.val = A'.val
    rw [← hX, piF1_idem]
  have hD := Dcan_mono hZ hH hFP hFP' hq hq' (A := retainedTripleCompress hG Z A.val)
    (A' := retainedTripleCompress hG Z' A'.val) (by rw [hAZ, hAZ', hAA]) (by rw [hAZ]; exact hAball)
  show (A - op.H (tripleDcan hG Z (V q₀) op a₃ (retainedTripleCompress hG Z A.val))).val =
    (A' - op'.H (tripleDcan hG Z' (V q₀) op' a₃ (retainedTripleCompress hG Z' A'.val))).val
  rw [Submodule.coe_sub, Submodule.coe_sub, hH, hD, hAA]

end WalkFamilies
end CoreLean
