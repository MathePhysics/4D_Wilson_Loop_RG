module

public import CoreLean.GridU4
public import CoreLean.GridDG7

@[expose] public section

/-! # `lem:derived-grid-maps`, DG6d: the data plaquettes

The point of a coarse site at an offset `v` is the point of the fine site at the offset `L^jv` (`levelPoint_ofs`), and the
corners of a data plaquette are the offsets `e_μ`, `e_ν`, `e_μ + e_ν` (`dataCorner_eq`).
-/

open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies SequenceAverages LatticePaths RetainedSmallField SequenceIndex Blocks RetainedGauge
  RetainedUnit MultiscaleAverages RetainedVariational

variable {N : ℕ}

/-- The point of a coarse site at an offset. -/
lemma levelPoint_ofs (S : SeqDom) {j : ℕ} (hj : j ≤ S.k) (x : Site (nn (hS S) S.mT S.k j)) (v : Fin 4 → ℤ) :
    levelPoint S j (ofs x v) =
      S.ef (ofs (upN (hS S) S.mT S.k j x) (fun σ => (((2 * hS S + 1) ^ j : ℕ) : ℤ) * v σ)) := by
  rw [levelPoint_eq_ef S hj, upN_ofs _ _ _ _ hj]

/-- The offset of a corner of a plaquette. -/
def cornerVec (μ ν : Fin 4) (a b : Bool) : Fin 4 → ℤ :=
  fun σ => (if a then (Pi.single μ 1 : Fin 4 → ℤ) σ else 0) + (if b then (Pi.single ν 1 : Fin 4 → ℤ) σ else 0)

/-- **The corners of a data plaquette are offsets.** -/
lemma dataCorner_eq (S : SeqDom) (j : ℕ) (μ ν : Fin 4) (x : Site (nn (hS S) S.mT S.k j)) (a b : Bool) :
    dataCorner S j μ ν x a b = ofs x (cornerVec μ ν a b) := by
  funext σ
  unfold dataCorner cornerVec ofs unit
  cases a <;> cases b <;> simp [Pi.single_apply] <;> split_ifs <;> (try simp) <;> ring

lemma abs_cornerVec_le (μ ν : Fin 4) (a b : Bool) (σ : Fin 4) : |cornerVec μ ν a b σ| ≤ 2 := by
  unfold cornerVec
  cases a <;> cases b <;> simp [Pi.single_apply] <;> split_ifs <;> norm_num

/-- The corners of the plaquette in the permuted directions. -/
lemma cornerVec_perm (τ : Equiv.Perm (Fin 4)) (μ ν : Fin 4) (a b : Bool) :
    cornerVec (τ μ) (τ ν) a b = cornerVec μ ν a b ∘ τ.symm := by
  funext i
  unfold cornerVec
  rw [← single_comp_symm τ μ 1, ← single_comp_symm τ ν 1]
  rfl

namespace WGrid

variable (G : WGrid) {m₁ mc m : ℕ} (hm : m ≤ G.T.k) (hm' : m ≤ G.T'.k) (hmc : mc ≤ G.T.mT)
  (hmc' : mc ≤ G.T'.mT) (Z : Set (Tor (ellT G.T.L G.T.mT))) (Z' : Set (Tor (ellT G.T'.L G.T'.mT)))

/-- The corners of a data plaquette over `x₀`, as fine offsets. -/
lemma dgCorner_pt {j : ℕ} (hjk : j ≤ G.T.k) {x₀ : Site (SequenceAverages.N0 G.T)}
    {x : Site (nn (SequenceAverages.hS (minimalSeq G.T m₁ mc Z m hm hmc)) (minimalSeq G.T m₁ mc Z m hm hmc).mT
      (minimalSeq G.T m₁ mc Z m hm hmc).k j)}
    (hx : upN (SequenceAverages.hS (minimalSeq G.T m₁ mc Z m hm hmc)) (minimalSeq G.T m₁ mc Z m hm hmc).mT
      (minimalSeq G.T m₁ mc Z m hm hmc).k j x = x₀) (μ ν : Fin 4) (a b : Bool) :
    levelPoint (minimalSeq G.T m₁ mc Z m hm hmc) j (dataCorner (minimalSeq G.T m₁ mc Z m hm hmc) j μ ν x a b) =
      (minimalSeq G.T m₁ mc Z m hm hmc).ef (ofs x₀ (fun σ =>
        (((2 * SequenceAverages.hS (minimalSeq G.T m₁ mc Z m hm hmc) + 1) ^ j : ℕ) : ℤ) * cornerVec μ ν a b σ)) := by
  rw [dataCorner_eq, levelPoint_ofs (minimalSeq G.T m₁ mc Z m hm hmc) hjk, hx]

lemma dgCorner_pt' {j : ℕ} (hjk' : j ≤ G.T'.k) {x₀' : Site (SequenceAverages.N0 G.T')}
    {x' : Site (nn (SequenceAverages.hS (minimalSeq G.T' m₁ mc Z' m hm' hmc')) (minimalSeq G.T' m₁ mc Z' m hm' hmc').mT
      (minimalSeq G.T' m₁ mc Z' m hm' hmc').k j)}
    (hx' : upN (SequenceAverages.hS (minimalSeq G.T' m₁ mc Z' m hm' hmc')) (minimalSeq G.T' m₁ mc Z' m hm' hmc').mT
      (minimalSeq G.T' m₁ mc Z' m hm' hmc').k j x' = x₀') (μ ν : Fin 4) (a b : Bool) :
    levelPoint (minimalSeq G.T' m₁ mc Z' m hm' hmc') j (dataCorner (minimalSeq G.T' m₁ mc Z' m hm' hmc') j μ ν x' a b) =
      (minimalSeq G.T' m₁ mc Z' m hm' hmc').ef (ofs x₀' (fun σ =>
        (((2 * SequenceAverages.hS (minimalSeq G.T m₁ mc Z m hm hmc) + 1) ^ j : ℕ) : ℤ) * cornerVec μ ν a b σ)) := by
  rw [dataCorner_eq, levelPoint_ofs (minimalSeq G.T' m₁ mc Z' m hm' hmc') hjk', hx']
  have e : SequenceAverages.hS (minimalSeq G.T' m₁ mc Z' m hm' hmc') =
      SequenceAverages.hS (minimalSeq G.T m₁ mc Z m hm hmc) := G.hS_eq
  rw [e]

end WGrid

namespace WGrid

variable (G : WGrid) {m₁ mc m : ℕ} (hm : m ≤ G.T.k) (hm' : m ≤ G.T'.k) (hmc : mc ≤ G.T.mT)
  (hmc' : mc ≤ G.T'.mT) (Z : Set (Tor (ellT G.T.L G.T.mT))) (Z' : Set (Tor (ellT G.T'.L G.T'.mT)))

/-- **The data plaquettes over `x₀ ∈ X` and over `τx₀` with corners in the supports correspond.** -/
theorem dataPlaq_corr
    (hZX : G.T.ef ⁻¹' Z ⊆ G.X) (hZZ : G.T'.ef ⁻¹' Z' = G.τ.map '' (G.T.ef ⁻¹' Z))
    (hΩ : ∀ i, 1 ≤ i → i ≤ m → G.T'.ef ⁻¹' minimalDomain G.T' m₁ mc Z' i =
      G.τ.map '' (G.T.ef ⁻¹' minimalDomain G.T m₁ mc Z i))
    (hΩX : ∀ i, 1 ≤ i → i ≤ m → G.T.ef ⁻¹' minimalDomain G.T m₁ mc Z i ⊆ G.X)
    {j : ℕ} (hjk : j ≤ G.T.k) (hjk' : j ≤ G.T'.k) (hsz : 4 * G.S.L ^ j < SequenceAverages.N0 G.T)
    (hsz' : 4 * G.S.L ^ j < SequenceAverages.N0 G.T') {x₀ : Site (SequenceAverages.N0 G.T)} (hx₀ : x₀ ∈ G.X)
    {x : Site (nn (SequenceAverages.hS (minimalSeq G.T m₁ mc Z m hm hmc)) (minimalSeq G.T m₁ mc Z m hm hmc).mT
      (minimalSeq G.T m₁ mc Z m hm hmc).k j)}
    {x' : Site (nn (SequenceAverages.hS (minimalSeq G.T' m₁ mc Z' m hm' hmc')) (minimalSeq G.T' m₁ mc Z' m hm' hmc').mT
      (minimalSeq G.T' m₁ mc Z' m hm' hmc').k j)}
    (hx : upN (SequenceAverages.hS (minimalSeq G.T m₁ mc Z m hm hmc)) (minimalSeq G.T m₁ mc Z m hm hmc).mT
      (minimalSeq G.T m₁ mc Z m hm hmc).k j x = x₀)
    (hx' : upN (SequenceAverages.hS (minimalSeq G.T' m₁ mc Z' m hm' hmc')) (minimalSeq G.T' m₁ mc Z' m hm' hmc').mT
      (minimalSeq G.T' m₁ mc Z' m hm' hmc').k j x' = G.τ.map x₀) (μ ν : Fin 4) :
    (IsDataPlaquette (minimalSeq G.T m₁ mc Z m hm hmc) j μ ν x ∧ ∀ a b,
      levelPoint (minimalSeq G.T m₁ mc Z m hm hmc) j (dataCorner (minimalSeq G.T m₁ mc Z m hm hmc) j μ ν x a b) ∈
        (minimalSeq G.T m₁ mc Z m hm hmc).ef '' (G.T.ef ⁻¹' Z)) ↔
    (IsDataPlaquette (minimalSeq G.T' m₁ mc Z' m hm' hmc') j (G.τ.σ μ) (G.τ.σ ν) x' ∧ ∀ a b,
      levelPoint (minimalSeq G.T' m₁ mc Z' m hm' hmc') j
          (dataCorner (minimalSeq G.T' m₁ mc Z' m hm' hmc') j (G.τ.σ μ) (G.τ.σ ν) x' a b) ∈
        (minimalSeq G.T' m₁ mc Z' m hm' hmc').ef '' (G.T'.ef ⁻¹' Z')) := by
  have hL : (2 * SequenceAverages.hS (minimalSeq G.T m₁ mc Z m hm hmc) + 1) = G.S.L := by
    show 2 * ((G.S.L - 1) / 2) + 1 = G.S.L
    obtain ⟨r, hr⟩ := G.S.L_odd
    omega
  -- the corner offsets are small
  have hw : ∀ a b, (∀ i, 2 * |(fun σ => (((2 * SequenceAverages.hS (minimalSeq G.T m₁ mc Z m hm hmc) + 1) ^ j : ℕ) : ℤ) *
      cornerVec μ ν a b σ) i| < (SequenceAverages.N0 G.T : ℤ)) ∧
      (∀ i, 2 * |(fun σ => (((2 * SequenceAverages.hS (minimalSeq G.T m₁ mc Z m hm hmc) + 1) ^ j : ℕ) : ℤ) *
      cornerVec μ ν a b σ) i| < (SequenceAverages.N0 G.T' : ℤ)) := by
    intro a b
    rw [hL]
    have hP : (0 : ℤ) ≤ ((G.S.L ^ j : ℕ) : ℤ) := by positivity
    have hb : ∀ i, |((G.S.L ^ j : ℕ) : ℤ) * cornerVec μ ν a b i| ≤ 2 * ((G.S.L ^ j : ℕ) : ℤ) := fun i => by
      rw [abs_mul, abs_of_nonneg hP]
      have := abs_cornerVec_le μ ν a b i
      nlinarith
    refine ⟨fun i => ?_, fun i => ?_⟩
    · have h1 := hb i
      have h2 : ((4 * G.S.L ^ j : ℕ) : ℤ) < SequenceAverages.N0 G.T := by exact_mod_cast hsz
      push_cast at h1 h2 ⊢; linarith
    · have h1 := hb i
      have h2 : ((4 * G.S.L ^ j : ℕ) : ℤ) < SequenceAverages.N0 G.T' := by exact_mod_cast hsz'
      push_cast at h1 h2 ⊢; linarith
  -- the corners in the domains
  have hΩc : ∀ a b i, levelPoint (minimalSeq G.T m₁ mc Z m hm hmc) j
      (dataCorner (minimalSeq G.T m₁ mc Z m hm hmc) j μ ν x a b) ∈ (minimalSeq G.T m₁ mc Z m hm hmc).Ω i ↔
      levelPoint (minimalSeq G.T' m₁ mc Z' m hm' hmc') j
        (dataCorner (minimalSeq G.T' m₁ mc Z' m hm' hmc') j (G.τ.σ μ) (G.τ.σ ν) x' a b) ∈ (minimalSeq G.T' m₁ mc Z' m hm' hmc').Ω i := by
    intro a b i
    rw [G.dgCorner_pt hm hmc Z hjk hx, G.dgCorner_pt' hm hm' hmc hmc' Z Z' hjk' hx', cornerVec_perm]
    exact G.minSeq_Ω_ofs_iff hm hm' hmc hmc' Z Z' hZX hZZ hΩ hΩX hx₀ (hw a b).1 (hw a b).2 i
  -- the corners in the supports
  have hWc : ∀ a b, levelPoint (minimalSeq G.T m₁ mc Z m hm hmc) j
      (dataCorner (minimalSeq G.T m₁ mc Z m hm hmc) j μ ν x a b) ∈
        (minimalSeq G.T m₁ mc Z m hm hmc).ef '' (G.T.ef ⁻¹' Z) ↔
      levelPoint (minimalSeq G.T' m₁ mc Z' m hm' hmc') j
          (dataCorner (minimalSeq G.T' m₁ mc Z' m hm' hmc') j (G.τ.σ μ) (G.τ.σ ν) x' a b) ∈
        (minimalSeq G.T' m₁ mc Z' m hm' hmc').ef '' (G.T'.ef ⁻¹' Z') := by
    intro a b
    rw [G.dgCorner_pt hm hmc Z hjk hx, G.dgCorner_pt' hm hm' hmc hmc' Z Z' hjk' hx', cornerVec_perm]
    have hi1 : ∀ {T₀ : SeqDom} {W : Set (Site (SequenceAverages.N0 T₀))} {s : Site (SequenceAverages.N0 T₀)},
        T₀.ef s ∈ T₀.ef '' W ↔ s ∈ W := fun {T₀ W s} =>
      ⟨fun ⟨y, hy, he⟩ => ef_inj he ▸ hy, fun h => ⟨s, h, rfl⟩⟩
    rw [hi1, hi1]
    have h := G.τ.ofs_mem_image_iff hZX hx₀ (hw a b).1 (hw a b).2
    rw [← hZZ] at h
    exact h.symm
  have hk : (minimalSeq G.T' m₁ mc Z' m hm' hmc').k = (minimalSeq G.T m₁ mc Z m hm hmc).k := G.hk
  constructor
  · rintro ⟨⟨h1, h2, ⟨a, b, h3⟩, h4⟩, h5⟩
    exact ⟨⟨by rw [hk]; exact h1, G.τ.σ.injective.ne h2, ⟨a, b, (hΩc a b j).1 h3⟩, fun a b h => h4 a b ((hΩc a b _).2 h)⟩,
      fun a b => (hWc a b).1 (h5 a b)⟩
  · rintro ⟨⟨h1, h2, ⟨a, b, h3⟩, h4⟩, h5⟩
    exact ⟨⟨by rw [← hk]; exact h1, fun h => h2 (congrArg G.τ.σ h), ⟨a, b, (hΩc a b j).2 h3⟩, fun a b h => h4 a b ((hΩc a b _).1 h)⟩,
      fun a b => (hWc a b).2 (h5 a b)⟩

end WGrid

end GridMaps
end CoreLean
