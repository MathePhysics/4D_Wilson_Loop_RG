import CoreLean.WalkVectorDirichletAdjoint

/-! Positivity of the cutoff sum of local vector inverses on the torus. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom WalkBridge PartitionUnity SmallFieldBlocks SFBounds
  SequenceOperators ConcretePairing PairConcrete
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

set_option maxHeartbeats 2800000 in
-- The cutoffs act on bonds of the fine lattice shared by the local sequences.
/-- Positivity of each retained local inverse gives positivity of
the first torus approximation by the square partition of unity. -/
theorem vector_torus_first_approx_positive (S : SeqDom) {G : GaugeGroup N} (hGc : IsClosed G.mats)
    (hG : G.LieInput) (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
    {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
    (hD : GridDirichlet S hM hR Set.univ) (U : Config N (SequenceAverages.N0 S))
    (hLocal : ∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      let D := scalarCubeDir (S := S) hM hR hme heM hD q
      let K := vectorCubeGreen hM hR hme heM hD hG U q
      ∀ f : Form1 N (SequenceAverages.N0 S), piF1 hG D f = f → (∀ i x, f i x ∈ G.lie) →
        (∀ i x, K f i x ∈ G.lie) ∧ (f ≠ 0 → 0 < (pairForm1 (aC T) (K f) f).re))
    (f : Form1 N (SequenceAverages.N0 S)) (hf : ∀ i x, f i x ∈ G.lie) :
    let H := fun q => HL (hWDir S hM hR hD q)
    let K := vectorCubeGreen hM hR hme heM hD hG U
    let K₀ := WalkIdentities.G0 H K
    (∀ i x, K₀ f i x ∈ G.lie) ∧ (f ≠ 0 → 0 < (pairForm1 (aC S) (K₀ f) f).re) := by
  classical
  let Cube := (WalkBridge.toScales S hM hR).Idx
  let Forms := Form1 N (SequenceAverages.N0 S)
  let H (q : Cube) : Module.End ℂ Forms := HL (hWDir S hM hR hD q)
  let K := vectorCubeGreen hM hR hme heM hD hG U
  let K₀ := WalkIdentities.G0 H K
  let B := pairForm1 (N := N) (n := SequenceAverages.N0 S) (aC S)
  let Q := toDomainsDirichlet S hM hR hD
  let c := hWDir S hM hR hD
  have hH (q : Cube) (J : Forms) (hJ : ∀ i x, J i x ∈ G.lie) :
      ∀ i x, H q J i x ∈ G.lie :=
    fun i x => G.smul_mem_lie (hJ i x) (c q x)
  have hOff (q : Cube) (hq : ¬ Q.InD q) : H q f = 0 := by
    funext i x
    change ((c q x : ℝ) : ℂ) • f i x = 0
    have hzero : c q x = 0 := by simp [c, Q, hWDir, Domains.hpu, hq]
    simp [hzero]
  have hFix (q : Cube) (hq : Q.InD q) :
      piF1 hG (scalarCubeDir hM hR hme heM hD q) (H q f) = H q f := by
    funext i x
    let D := scalarCubeDir hM hR hme heM hD q
    change (bondsOf D i).indicator (fun z => piProj hG (H q f i z)) x = H q f i x
    by_cases hcx : c q x = 0
    · have hx : H q f i x = 0 := by
        change (c q x : ℂ) • f i x = 0
        simp [hcx]
      by_cases h : x ∈ bondsOf D i
      · simp [Set.indicator_of_mem h, hx, piProj]
      · rw [Set.indicator_of_notMem h, hx]
    have hb := hW_bond_cubeD hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      (dir_cutoff_ne_zero hM hR hD hcx) i
    have hx : x ∈ bondsOf D i := by
      change x ∈ D ∧ x + unit _ i ∈ D
      have he : D = (S.ef ⁻¹' Set.univ) ∩
          cubeDir hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) := by
        dsimp only [D, scalarCubeDir]
        exact dite_eq_left hq
      rw [he]
      exact ⟨⟨Set.mem_univ _, hb.1⟩, ⟨Set.mem_univ _, hb.2⟩⟩
    rw [Set.indicator_of_mem hx]
    exact RelativeAverage.piProj_self hG (GaugeGroup.lie_subset_lieC (hH q f hf i x))
  have hReal (q : Cube) : ∀ i x, K q (H q f) i x ∈ G.lie := by
    by_cases hq : Q.InD q
    · exact (hLocal q hq (H q f) (hFix q hq) (hH q f hf)).1
    · rw [hOff q hq, map_zero]
      exact fun _ _ => G.zero_mem_lie
  have hTerm (q : Cube) : B (H q (K q (H q f))) f = B (K q (H q f)) (H q f) :=
    HL_pairForm1_symm (aC S) (c q) _ _
  have hTermPos (q : Cube) (hq : Q.InD q) (hn : H q f ≠ 0) :
      0 < (B (H q (K q (H q f))) f).re := by
    rw [hTerm]
    exact (hLocal q hq (H q f) (hFix q hq) (hH q f hf)).2 hn
  change (∀ i x, K₀ f i x ∈ G.lie) ∧ (f ≠ 0 → 0 < (B (K₀ f) f).re)
  have he : K₀ f = ∑ q : Cube, H q (K q (H q f)) := by
    simp only [K₀, WalkIdentities.G0, LinearMap.sum_apply, mul_apply_eq_comp]
  constructor
  · intro i x
    rw [he, Finset.sum_apply, Finset.sum_apply]
    exact RelativeAverage.sum_mem_lie G hGc _ _ fun q _ => hH q _ (hReal q) i x
  · intro hf0
    obtain ⟨i, x, hx⟩ : ∃ i x, f i x ≠ 0 := by
      by_contra! h
      exact hf0 (funext fun i => funext fun x => h i x)
    obtain ⟨q, hq⟩ : ∃ q : Cube, c q x ≠ 0 := by
      by_contra! hn
      have hs := hWDir_sum S hM hR hD (Set.mem_univ (S.ef x))
      change ∑ q : Cube, c q x ^ 2 = 1 at hs
      simp [hn] at hs
    have hqD : Q.InD q := by
      by_contra hn
      exact hq (by simp [c, Q, hWDir, Domains.hpu, hn])
    have hqf : H q f ≠ 0 := by
      intro hz
      have hh := congrFun (congrFun hz i) x
      change (c q x : ℂ) • f i x = 0 at hh
      exact hx ((smul_eq_zero.mp hh).resolve_left (Complex.ofReal_ne_zero.mpr hq))
    have hnn (q : Cube) : 0 ≤ (B (H q (K q (H q f))) f).re := by
      by_cases hz : H q f = 0
      · simp [hz, B]
      have hact : Q.InD q := by
        by_contra hn
        exact hz (hOff q hn)
      exact (hTermPos q hact hz).le
    rw [he, map_sum, LinearMap.sum_apply, Complex.re_sum]
    exact lt_of_lt_of_le (hTermPos q hqD hqf)
      (Finset.single_le_sum (fun q _ => hnn q) (Finset.mem_univ q))

end CoreLean.WalkLocal
