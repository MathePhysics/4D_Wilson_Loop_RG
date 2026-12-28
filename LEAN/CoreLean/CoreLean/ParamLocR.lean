module

public import CoreLean.ParamBackground
public import CoreLean.ParamLocE
public import CoreLean.ParamLocO

@[expose] public section

/-!
# `prop:parameter-field`(iv): the geometry of the components of `Y(σ)`

If `C` splits `Y(σ)` (every enlarged cube `□̃⁹ ⊆ Y(σ)` of the domain lies in `C` or is disjoint from it), the points of
`Z(σ)`, the cubes of the rows and of the points of the enlargements, and the points within distance `4` of `Z(σ)` lie
in the cube `□̃⁵` of a cube with `□̃⁹ ⊆ Y(σ)` (`cube_in_enl5`, `enl_of_dinf`), so they lie on the side of `C` of their
points of `Z(σ)`: `locGeom_of_split`.
-/

open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity SequenceOperators Transports
  Filter Topology

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} {RW : ℕ}

local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Fine" => Site (SequenceAverages.N0 S)

/-- The distance of two sites is their `ℓ^∞`-distance times `a₀`. -/
theorem dist_ef_eq (a b : Fine) : dist (S.ef a) (S.ef b) = (Blocks.dinf a b : ℝ) * SequenceAverages.a0 S := by
  rw [dist_eq_norm]
  show ‖emb S.L S.k S.mT a - emb S.L S.k S.mT b‖ = _
  rw [norm_emb_sub S.Lpos (N0_eq S)]

/-- **A site within `ℓ^∞`-distance `4` of a site of `□̃^r` lies in `□̃^{r+1}`.** -/
theorem enl_of_dinf {q : Cube S hM hR} {r : ℕ} {w z : Fine} (hw : w ∈ enl q r) (hz : Blocks.dinf z w ≤ 4) :
    z ∈ enl q (r + 1) := by
  have hw' : dist (S.ef w) (cubeC hM hR (q := q)) ≤ ((r : ℕ) + 1 : ℝ) * sM S q.1 := hw
  show dist (S.ef z) (cubeC hM hR (q := q)) ≤ (((r + 1 : ℕ) : ℝ) + 1) * sM S q.1
  have h1 : dist (S.ef z) (S.ef w) ≤ 4 * SequenceAverages.a0 S := by
    rw [dist_ef_eq]
    have : (Blocks.dinf z w : ℝ) ≤ 4 := by exact_mod_cast hz
    exact mul_le_mul_of_nonneg_right this (SequenceAverages.a0_pos S).le
  have h2 := dist_triangle (S.ef z) (S.ef w) (cubeC hM hR (q := q))
  have hsM : 4 * SequenceAverages.a0 S ≤ sM S q.1 := by
    have hM12 : (12 : ℝ) ≤ ((S.L ^ S.mM : ℕ) : ℝ) := by exact_mod_cast hM
    have hsp : SequenceAverages.a0 S ≤ sp S.L S.k q.1 := by
      have : SequenceAverages.a0 S = sp S.L S.k 0 := by unfold sp; simp [SequenceAverages.a0]
      rw [this]; exact sp_le_of_le (Nat.zero_le _)
    have ha0 := (SequenceAverages.a0_pos S).le
    unfold sM
    nlinarith only [hM12, hsp, ha0]
  push_cast
  linarith only [h1, h2, hw', hsM]

/-- The site of a point of `Z(σ)` lies in `□̃⁴` of a cube with `□̃⁹ ⊆ Y(σ)`. -/
theorem ZSigma_site {m n : ℕ} {Yc σ : Set Torus} {x : Fine} (hx : S.ef x ∈ ZSigma hD m n Yc σ) :
    ∃ q : Cube S hM hR, (toDomainsDirichlet S hM hR hD).InD q ∧ enl q 9 ⊆ YSigma (S := S) m n Yc σ ∧
      x ∈ enl q 4 := by
  obtain ⟨q, hq, hY, w, hw, hwx⟩ := hx
  have : w = x := emb_injective S.Lpos (N0_eq S) hwx
  exact ⟨q, hq, hY, this ▸ hw⟩

/-- **`C` splitting `Y(σ)` gives the geometry of a component of `Z(σ)`.** -/
theorem locGeom_of_split {m n : ℕ} {Yc σ : Set Torus} {C : Set Torus}
    (hsplit : SplitBy (hD := hD) (RW := RW) (YSigma (S := S) m n Yc σ) (S.ef ⁻¹' C)) (hR' : 12 * S.L ≤ S.R)
    (h12 : 12 * (S.L : ℝ) ^ 2 ≤ ((S.L ^ S.mM : ℕ) : ℝ)) :
    LocGeom (S := S) (ZSigma hD m n Yc σ) C := by
  -- the side of a cube with `□̃⁹ ⊆ Y(σ)`
  have side : ∀ q : Cube S hM hR, (toDomainsDirichlet S hM hR hD).InD q → enl q 9 ⊆ YSigma (S := S) m n Yc σ →
      ∀ z z' : Fine, z ∈ enl q 9 → z' ∈ enl q 9 → (S.ef z ∈ C ↔ S.ef z' ∈ C) := by
    intro q hq hY z z' hz hz'
    rcases hsplit q hq 0 (Nat.zero_le _) (by simpa using hY) with hin | hout
    · have h1 : z ∈ S.ef ⁻¹' C := hin (by simpa using hz)
      have h2 : z' ∈ S.ef ⁻¹' C := hin (by simpa using hz')
      exact ⟨fun _ => h2, fun _ => h1⟩
    · have h1 : z ∉ S.ef ⁻¹' C := Set.disjoint_left.1 hout (by simpa using hz)
      have h2 : z' ∉ S.ef ⁻¹' C := Set.disjoint_left.1 hout (by simpa using hz')
      exact ⟨fun h => absurd h h1, fun h => absurd h h2⟩
  have h59 : ∀ q : Cube S hM hR, enl q 5 ⊆ enl q 9 := fun q => enl_mono q (by norm_num)
  have h49 : ∀ q : Cube S hM hR, enl q 4 ⊆ enl q 9 := fun q => enl_mono q (by norm_num)
  -- the cubes of the points of `Z(σ)` and of their enlargements
  have hcube : ∀ (t : Torus), t ∈ ZSigma hD m n Yc σ → ∀ (x : Torus),
      dist x t ≤ 4 * sp S.L S.k ((S.toContSeq).D.scale t + 1) →
      ∀ z : Fine, S.ef z ∈ retainedTripleSetCube x → (S.ef z ∈ C ↔ t ∈ C) := by
    intro t ht x hx z hz
    obtain ⟨q, hq, hY, w, hw, rfl⟩ := ht
    have hz5 : z ∈ enl q 5 := by
      show dist (S.ef z) (cubeC hM hR (q := q)) ≤ ((5 : ℕ) + 1 : ℝ) * sM S q.1
      exact cube_in_enl5 hD hq hR' h12 hw hx hz
    exact side q hq hY z w (h59 q hz5) (h49 q hw)
  refine ⟨fun x hx w hw => ?_, fun b hb z hz => ?_, fun b hb z hz => ?_, fun x hx z hz => ?_,
    fun x hx z hz => ?_⟩
  · obtain ⟨q, hq, hY, hxq⟩ := ZSigma_site hx
    exact side q hq hY w x (enl_mono q (by norm_num) (enl_of_dinf hxq hw)) (h49 q hxq)
  · have h0 : dist b.val.val.2.1 b.val.val.2.1 ≤ 4 * sp S.L S.k ((S.toContSeq).D.scale b.val.val.2.1 + 1) := by
      rw [dist_self]; exact mul_nonneg (by norm_num) (Lattices.sp_pos (k := S.k) S.Lpos _).le
    exact (hcube _ b.property _ h0 z hz).2 hb
  · have h0 : dist b.val.val.2.1 b.val.val.2.1 ≤ 4 * sp S.L S.k ((S.toContSeq).D.scale b.val.val.2.1 + 1) := by
      rw [dist_self]; exact mul_nonneg (by norm_num) (Lattices.sp_pos (k := S.k) S.Lpos _).le
    exact fun h => hb ((hcube _ b.property _ h0 z hz).1 h)
  · obtain ⟨t, ⟨htZ, htC⟩, hxt⟩ := hx
    exact (hcube t htZ x hxt z hz).2 htC
  · obtain ⟨t, ⟨htZ, htC⟩, hxt⟩ := hx
    exact fun h => htC ((hcube t htZ x hxt z hz).1 h)

end WalkFamilies
end CoreLean
