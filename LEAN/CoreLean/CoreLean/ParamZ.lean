module

public import CoreLean.BlockExtensionFinal
public import CoreLean.SupW9
public import CoreLean.MW2e3
public import CoreLean.LieParam
public import CoreLean.KindsTriple

@[expose] public section

/-!
# The set `Z(σ)` of `prop:parameter-field`

BALABAN_CORE.tex l. 10484: `Z(σ)` is the union of the cubes `□̃⁴` of the cubes `□ ∈ 𝒟` with `□̃⁹ ⊆ Y(σ)`. A walk of
the radius `0` at an end whose set lies in `Y(σ)` has `□̃⁹ ⊆ X(ω) ⊆ Y(σ)` at that end (`enl_first_sub_X`,
`enl_last_sub_X`), so the bonds at the sites of `□̃⁰` of that end are bonds of `Z(σ)`: their first ends lie in
`□̃⁰ ⊆ □̃⁴`, their second ends in `□̃¹ ⊆ □̃⁴` (`enl_succ_of_dinf`).
* `ZSigma`, `bonds_enl0_sub_Z`, `walk_first_bonds`, `walk_last_bonds`, `enl4_sub_Z`,
  `walk_first_enl4_sub_Z`, `walk_last_enl4_sub_Z`, `blockTilde_sub_enlargement`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SequenceOperators

variable {N : ℕ} {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {ΩD : Set (Tor (ellT S.L S.mT))}

local notation "Torus" => Tor (ellT S.L S.mT)

variable (hD : GridDirichlet S hM hR ΩD) in
/-- **`Z(σ)`** (core l. 10484): the union of the cubes `□̃⁴` of the cubes `□ ∈ 𝒟` with `□̃⁹ ⊆ Y(σ)`. -/
def ZSigma (m n : ℕ) (Yc σ : Set Torus) : Set Torus :=
  {t | ∃ q : Cube S hM hR, (toDomainsDirichlet S hM hR hD).InD q ∧ enl q 9 ⊆ YSigma (S := S) m n Yc σ ∧
    ∃ x ∈ enl q 4, S.ef x = t}

variable {hD : GridDirichlet S hM hR ΩD} {RW : ℕ}

/-- The bonds at the sites of `□̃⁰` of a cube with `□̃⁹ ⊆ Y(σ)` are bonds of `Z(σ)`. -/
lemma bonds_enl0_sub_Z (hM3 : 3 ≤ S.mM) {m n : ℕ} {Yc σ : Set Torus} {q : Cube S hM hR}
    (hq : (toDomainsDirichlet S hM hR hD).InD q) (hY : enl q 9 ⊆ YSigma (S := S) m n Yc σ) (μ : Fin 4)
    {x : Site (SequenceAverages.N0 S)} (hx : x ∈ enl q 0) :
    x ∈ bondsOf (S.ef ⁻¹' ZSigma hD m n Yc σ) μ := by
  have hL : (1 : ℝ) ≤ (S.L : ℝ) := by exact_mod_cast S.Lpos
  have hd : (Blocks.dinf (x + unit _ μ) x : ℝ) ≤ 2 * (S.L : ℝ) ^ ((q.1 : ℕ) + 2) := by
    have h1 : (Blocks.dinf (x + unit _ μ) x : ℝ) ≤ 1 := by exact_mod_cast dinf_add_unit x μ
    have h2 : (1 : ℝ) ≤ (S.L : ℝ) ^ ((q.1 : ℕ) + 2) := one_le_pow₀ hL
    linarith
  have h1 : x + unit _ μ ∈ enl q 1 := enl_succ_of_dinf hM3 hx hd
  exact ⟨⟨q, hq, hY, x, CoreLean.WalkFamilies.enl_mono q (by norm_num) hx, rfl⟩,
    ⟨q, hq, hY, x + unit _ μ, CoreLean.WalkFamilies.enl_mono q (by norm_num) h1, rfl⟩⟩

/-- **The first end**: for a walk with the first radius `0` whose set lies in `Y(σ)`, the bonds at the sites of
`□̃⁰` of its first cube are bonds of `Z(σ)`. -/
lemma walk_first_bonds (hM3 : 3 ≤ S.mM) {m n : ℕ} {Yc σ : Set Torus} (ω : RWalk hD RW) (h0 : ω.first.2 = 0)
    (hX : ω.X ⊆ YSigma (S := S) m n Yc σ) (μ : Fin 4) {x : Site (SequenceAverages.N0 S)}
    (hx : x ∈ enl ω.first.1 0) : x ∈ bondsOf (S.ef ⁻¹' ZSigma hD m n Yc σ) μ :=
  bonds_enl0_sub_Z hM3 (ω.mem _ (List.head_mem ω.ne)).1 ((enl_first_sub_X ω h0).trans hX) μ hx

/-- **The last end**, likewise. -/
lemma walk_last_bonds (hM3 : 3 ≤ S.mM) {m n : ℕ} {Yc σ : Set Torus} (ω : RWalk hD RW) (h0 : ω.last.2 = 0)
    (hX : ω.X ⊆ YSigma (S := S) m n Yc σ) (μ : Fin 4) {x : Site (SequenceAverages.N0 S)}
    (hx : x ∈ enl ω.last.1 0) : x ∈ bondsOf (S.ef ⁻¹' ZSigma hD m n Yc σ) μ :=
  bonds_enl0_sub_Z hM3 (ω.mem _ (List.getLast_mem ω.ne)).1 ((enl_last_sub_X ω h0).trans hX) μ hx

/-- `□̃⁴ ⊆ Z(σ)` for a cube of `𝒟` with `□̃⁹ ⊆ Y(σ)`. -/
lemma enl4_sub_Z {m n : ℕ} {Yc σ : Set Torus} {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (hY : enl q 9 ⊆ YSigma (S := S) m n Yc σ) : enl q 4 ⊆ S.ef ⁻¹' ZSigma hD m n Yc σ :=
  fun x hx => ⟨q, hq, hY, x, hx, rfl⟩

/-- The cube `□̃^{r+4}` of the first cube of a walk with the first radius `0` and `X(ω) ⊆ Y(σ)` lies in `Z(σ)`. -/
lemma walk_first_enl4_sub_Z {m n : ℕ} {Yc σ : Set Torus} (ω : RWalk hD RW) (h0 : ω.first.2 = 0)
    (hX : ω.X ⊆ YSigma (S := S) m n Yc σ) : enl ω.first.1 (ω.first.2 + 4) ⊆ S.ef ⁻¹' ZSigma hD m n Yc σ := by
  rw [h0, zero_add]
  exact enl4_sub_Z (ω.mem _ (List.head_mem ω.ne)).1 ((enl_first_sub_X ω h0).trans hX)

/-- The cube `□̃^{r+4}` of the last cube, likewise. -/
lemma walk_last_enl4_sub_Z {m n : ℕ} {Yc σ : Set Torus} (ω : RWalk hD RW) (h0 : ω.last.2 = 0)
    (hX : ω.X ⊆ YSigma (S := S) m n Yc σ) : enl ω.last.1 (ω.last.2 + 4) ⊆ S.ef ⁻¹' ZSigma hD m n Yc σ := by
  rw [h0, zero_add]
  exact enl4_sub_Z (ω.mem _ (List.getLast_mem ω.ne)).1 ((enl_last_sub_X ω h0).trans hX)

/-- **The windows of the points of `Z` lie in its enlargement**: `Δ̃(y) ⊆ Z̃` for `y ∈ Z` (`Δ̃(y)` lies within
`L^{j(y)}` fine steps of `y`, `L^{j}a₀ = a_j ≤ 4a_{j+1}`). -/
lemma blockTilde_sub_enlargement {Z : Set Torus} (y : Bp S) (hy : S.ef y.1 ∈ Z) {x : Site (SequenceAverages.N0 S)}
    (hx : x ∈ blockTilde y) : S.ef x ∈ retainedTripleSetEnlargement Z := by
  refine ⟨S.ef y.1, hy, ?_⟩
  have he := eta_pos (k := S.k) S.Lpos
  have hL : (1 : ℝ) ≤ (S.L : ℝ) := by exact_mod_cast S.Lpos
  have hd : (Blocks.dinf x y.1 : ℝ) ≤ (S.L : ℝ) ^ (S.toDomSeq.sc y.1) := by exact_mod_cast hx.le
  have hp : (S.L : ℝ) ^ (S.toDomSeq.sc y.1) ≤ 4 * (S.L : ℝ) ^ (S.toDomSeq.sc y.1 + 1) := by
    have h0 : (0 : ℝ) ≤ (S.L : ℝ) ^ (S.toDomSeq.sc y.1) := pow_nonneg (by positivity) _
    rw [pow_succ]
    calc (S.L : ℝ) ^ (S.toDomSeq.sc y.1) ≤ (S.L : ℝ) ^ (S.toDomSeq.sc y.1) * S.L := le_mul_of_one_le_right h0 hL
      _ ≤ 4 * ((S.L : ℝ) ^ (S.toDomSeq.sc y.1) * S.L) := le_mul_of_one_le_left (mul_nonneg h0 (by positivity))
          (by norm_num)
  rw [dist_eq_norm, norm_emb_sub S.Lpos (SequenceAverages.N0_eq S), ← SeqDom.sc_eq S y.1]
  unfold sp
  calc (Blocks.dinf x y.1 : ℝ) * eta S.L S.k ≤ (S.L : ℝ) ^ (S.toDomSeq.sc y.1) * eta S.L S.k :=
        mul_le_mul_of_nonneg_right hd he.le
    _ ≤ 4 * (S.L : ℝ) ^ (S.toDomSeq.sc y.1 + 1) * eta S.L S.k := mul_le_mul_of_nonneg_right hp he.le
    _ = 4 * ((S.L : ℝ) ^ (S.toDomSeq.sc y.1 + 1) * eta S.L S.k) := by ring

end WalkFamilies
end CoreLean

end
