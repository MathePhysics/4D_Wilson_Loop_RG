import CoreLean.WalkVectorDirichletAdjoint

/-! Positivity of the cutoff sum of local vector inverses on the retained domain. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom WalkBridge PartitionUnity SmallFieldBlocks SFBounds
  SequenceOperators ConcretePairing PairConcrete
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

section Retained

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N} (hG : G.LieInput)

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Op" => Module.End ℂ Forms

variable (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)

set_option quotPrecheck false in
local notation "Cube" => (WalkBridge.toScales S hM hR).Idx

/-- Local positivity and reality of the clipped inverses on the
retained bond forms of the walk cubes. -/
def RetainedVectorLocalPositive (U : Config N (SequenceAverages.N0 S)) : Prop :=
  ∀ q : Cube, ∀ hq : (toDomainsDirichlet S hM hR hD).InD q,
    let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
    let C := scalarCubeDir (S := S) hM hR hme heM hD q
    let K := vectorCubeGreen hM hR hme heM hD hG U q
    ∀ f : Forms, piF1 hG C f = f → (∀ i x, f i x ∈ G.lie) →
      (∀ i x, K f i x ∈ G.lie) ∧ (f ≠ 0 → 0 < (pairForm1 (aC T) (K f) f).re)

set_option maxHeartbeats 1500000 in
-- Both nested compressions act on the same fine bond space.
private theorem dirichlet_cutoff_input_fixed (q : Cube)
    (hq : (toDomainsDirichlet S hM hR hD).InD q) (f : Forms)
    (hf : piF1 hG (S.ef ⁻¹' ΩD) f = f) :
    piF1 hG (scalarCubeDir hM hR hme heM hD q) (HL (hWDir S hM hR hD q) f) =
      HL (hWDir S hM hR hD q) f := by
  let D := S.ef ⁻¹' ΩD
  let C := scalarCubeDir (S := S) hM hR hme heM hD q
  let w := hWDir S hM hR hD q
  let v := HL w f
  have hv : piF1 hG D v = v := by
    dsimp only [v, D]
    rw [piF1_hmul, hf]
  have hCD := scalarCubeDir_subset hM hR hme heM hD q
  funext i x
  have hh := congrFun (congrFun hv i) x
  change (bondsOf D i).indicator (fun z => piProj hG (v i z)) x = v i x at hh
  change (bondsOf C i).indicator (fun z => piProj hG (v i z)) x = v i x
  by_cases hx : x ∈ bondsOf D i
  · by_cases hxC : x ∈ bondsOf C i
    · rw [Set.indicator_of_mem hxC]
      rwa [Set.indicator_of_mem hx] at hh
    · rw [Set.indicator_of_notMem hxC]
      have hw : w x = 0 := by
        by_contra hw'
        have hb := hW_bond_cubeD hM hR (inD_of_inDdir S hM hR hD hq) hme heM
          (dir_cutoff_ne_zero hM hR hD hw') i
        apply hxC
        change x ∈ C ∧ x + unit _ i ∈ C
        simp only [C, scalarCubeDir, dite_eq_left hq]
        exact ⟨⟨hx.1, hb.1⟩, ⟨hx.2, hb.2⟩⟩
      change 0 = (w x : ℂ) • f i x
      simp [hw]
  · have hxC : x ∉ bondsOf C i := fun h => hx ⟨hCD h.1, hCD h.2⟩
    rw [Set.indicator_of_notMem hxC]
    rwa [Set.indicator_of_notMem hx] at hh

set_option maxHeartbeats 2400000 in
-- The new proof uses the retained partition and the two local bond endpoints.
/-- The first approximation is positive on nonzero retained real bond
forms. The cutoffs only use local positivity on the clipped domains. -/
theorem retained_vector_first_approx_positive (hGc : IsClosed G.mats)
    (U : Config N (SequenceAverages.N0 S)) (hLocal : RetainedVectorLocalPositive hG hM hR hme heM hD U)
    (f : Forms) (hP : piF1 hG (S.ef ⁻¹' ΩD) f = f)
    (hf : ∀ i x, f i x ∈ G.lie) :
    let H := fun q => HL (hWDir S hM hR hD q)
    let K₀ := WalkIdentities.G0 H (vectorCubeGreen hM hR hme heM hD hG U)
    (∀ i x, K₀ f i x ∈ G.lie) ∧ (f ≠ 0 → 0 < (pairForm1 (aC S) (K₀ f) f).re) := by
  classical
  let H (q : Cube) : Op := HL (hWDir S hM hR hD q)
  let K := vectorCubeGreen hM hR hme heM hD hG U
  let w := hWDir S hM hR hD
  let K₀ := WalkIdentities.G0 H K
  let B := pairForm1 (N := N) (n := SequenceAverages.N0 S) (aC S)
  let Q := toDomainsDirichlet S hM hR hD
  have hH (q : Cube) (u : Forms) (hu : ∀ i x, u i x ∈ G.lie) :
      ∀ i x, H q u i x ∈ G.lie := fun i x => G.smul_mem_lie (hu i x) (w q x)
  have hOff (q : Cube) (hq : ¬ Q.InD q) : H q f = 0 := by
    funext i x
    change (w q x : ℂ) • f i x = 0
    simp [w, Q, hWDir, Domains.hpu, hq]
  have hTerm (q : Cube) (hq : Q.InD q) :=
    hLocal q hq (H q f) (dirichlet_cutoff_input_fixed hG hM hR hme heM hD q hq f hP)
      (hH q f hf)
  have hReal (q : Cube) : ∀ i x, K q (H q f) i x ∈ G.lie := by
    by_cases hq : Q.InD q
    · exact (hTerm q hq).1
    · rw [hOff q hq, map_zero]
      exact fun _ _ => G.zero_mem_lie
  have hTermPos (q : Cube) (hq : Q.InD q) (hn : H q f ≠ 0) :
      0 < (B (H q (K q (H q f))) f).re := by
    have hsym := HL_pairForm1_symm (aC S) (w q) (K q (H q f)) f
    change B (H q (K q (H q f))) f = B (K q (H q f)) (H q f) at hsym
    rw [hsym]
    exact (hTerm q hq).2 hn
  have he : K₀ f = ∑ q : Cube, H q (K q (H q f)) := by
    simp only [K₀, WalkIdentities.G0, LinearMap.sum_apply, mul_apply_eq_comp]
  change (∀ i x, K₀ f i x ∈ G.lie) ∧ (f ≠ 0 → 0 < (B (K₀ f) f).re)
  constructor
  · intro i x
    rw [he, Finset.sum_apply, Finset.sum_apply]
    exact RelativeAverage.sum_mem_lie G hGc _ _ fun q _ => hH q _ (hReal q) i x
  · intro hf0
    obtain ⟨i, x, hx⟩ : ∃ i x, f i x ≠ 0 := by
      by_contra! h
      exact hf0 (funext fun i => funext fun x => h i x)
    have hxD : x ∈ bondsOf (S.ef ⁻¹' ΩD) i := by
      by_contra hn
      have h := congrFun (congrFun hP i) x
      change (bondsOf (S.ef ⁻¹' ΩD) i).indicator (fun z => piProj hG (f i z)) x = f i x at h
      rw [Set.indicator_of_notMem hn] at h
      exact hx h.symm
    obtain ⟨q, hq⟩ : ∃ q : Cube, w q x ≠ 0 := by
      by_contra! hn
      have hs := hWDir_sum S hM hR hD hxD.1
      change ∑ q : Cube, w q x ^ 2 = 1 at hs
      simp [hn] at hs
    have hqD : Q.InD q := by
      by_contra hn
      exact hq (by simp [w, Q, hWDir, Domains.hpu, hn])
    have hqf : H q f ≠ 0 := by
      intro hz
      have hh := congrFun (congrFun hz i) x
      change (w q x : ℂ) • f i x = 0 at hh
      exact hx ((smul_eq_zero.mp hh).resolve_left (Complex.ofReal_ne_zero.mpr hq))
    have hnn (r : Cube) : 0 ≤ (B (H r (K r (H r f))) f).re := by
      by_cases hz : H r f = 0
      · simp [hz, B]
      have hact : Q.InD r := by
        by_contra hn
        exact hz (hOff r hn)
      exact (hTermPos r hact hz).le
    rw [he, map_sum, LinearMap.sum_apply, Complex.re_sum]
    exact lt_of_lt_of_le (hTermPos q hqD hqf)
      (Finset.single_le_sum (fun r _ => hnn r) (Finset.mem_univ q))

end Retained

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
  have hP : piF1 hG (S.ef ⁻¹' (Set.univ : Set (Tor (ellT S.L S.mT)))) f = f := by
    funext i x
    change (bondsOf (S.ef ⁻¹' Set.univ) i).indicator (fun z => piProj hG (f i z)) x = f i x
    rw [Set.indicator_of_mem (show x ∈ bondsOf (S.ef ⁻¹' Set.univ) i from ⟨trivial, trivial⟩)]
    exact RelativeAverage.piProj_self hG (GaugeGroup.lie_subset_lieC (hf i x))
  exact retained_vector_first_approx_positive hG hM hR hme heM hD hGc U hLocal f hP hf

end CoreLean.WalkLocal
