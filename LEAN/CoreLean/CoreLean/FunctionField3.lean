/-
`lem:function-field` of BALABAN_CORE.tex, the decomposition and `𝓔₁² = 0` from the structure of the blocks ("The entry
`𝒴[c, c']` vanishes unless a bond of the support of `φ_{c'}` belongs to `𝖡_c`, that is, unless the block `Δ(y_{c'})` meets
`B^j(c)`. By the first paragraph this requires `j(c') = j` and `y_{c'} ∈ {c₋, c₊}`, or `j(c') = j - 1` and `y_{c'}` in the
block of an end of `c` which does not lie in `Ω_j`"; "The product `𝓔₁²` vanishes"):

The setting: sites with a pseudometric; points `y` of `𝐁` with blocks `Δ(y)` which are disjoint for distinct points and
scales `j(y)`; bonds `c` of the layers with a scale `j(c)`, two ends, the point `y_c` (an end in `Ω_{j(c)}`, of scale `j(c)`), the
set `𝖡_c` of the bonds of its average, contained in the scale-`j(c)` cubes of its ends. The first paragraph of the core's proof
enters as the description of these cubes: the cube of an end in `Ω_j` is the block of a point of scale `j`, and a block which
meets the cube of an end outside `Ω_j` is that of a point of scale `j - 1` in that cube. `φ_{c'}` is supported in `Δ(y_{c'})`
(`lem:bumps`(i)) and the average at `c` reads `𝖡_c` only (the locality of `Q`, `Qat_congrB`).

* `entry_rel`: a nonzero entry of `𝓔₁` (the entries with `j(c') = j(c) - 1`) has `y_{c'}` in the cube of an end of `c` outside
  `Ω_{j(c)}`;
* `E1_sq_zero'`: `Σ_{c'}𝓔₁[c, c']𝓔₁[c', c''] = 0`, by `sep_contra` with the bond lengths `a_{j(c)}` and the cubes of the
  radius `a_{j(c)}/2`.
-/
module

public import CoreLean.FunctionField2

@[expose] public section

noncomputable section

namespace CoreLean
namespace FunctionField3

variable {X Bp C R : Type*} [PseudoMetricSpace X] [Fintype C] [Semiring R]

/-- The data of the layers and their averages. -/
structure LayerData (X Bp C : Type*) where
  Ω : ℕ → Set X
  a : ℕ → ℝ
  Blk : Bp → Set X
  sc : Bp → ℕ
  pos : Bp → X
  jc : C → ℕ
  ends : C → Fin 2 → X
  yC : C → Bp
  Bset : C → Set X
  Cube : C → Fin 2 → Set X

variable (D : LayerData X Bp C)

/-- The hypotheses: the structure of the blocks and of the cubes (the first paragraph of the proof), the geometry, and
the separation. -/
structure LayerHyp : Prop where
  disj : ∀ y y', (D.Blk y ∩ D.Blk y').Nonempty → y = y'
  yC_sc : ∀ c, D.sc (D.yC c) = D.jc c
  yC_mem : ∀ c, D.pos (D.yC c) ∈ D.Ω (D.jc c)
  Bsub : ∀ c, D.Bset c ⊆ D.Cube c 0 ∪ D.Cube c 1
  cube_in : ∀ c i, D.ends c i ∈ D.Ω (D.jc c) → ∃ y, D.Cube c i = D.Blk y ∧ D.sc y = D.jc c
  cube_out : ∀ c i, D.ends c i ∉ D.Ω (D.jc c) → ∀ y, (D.Blk y ∩ D.Cube c i).Nonempty →
    D.sc y + 1 = D.jc c ∧ D.pos y ∈ D.Cube c i
  len : ∀ c i, dist (D.pos (D.yC c)) (D.ends c i) ≤ D.a (D.jc c)
  rad : ∀ c i, ∀ z ∈ D.Cube c i, dist (D.ends c i) z ≤ D.a (D.jc c) / 2
  sep : ∀ j, ∀ x ∈ D.Ω (j + 1), ∀ z, dist x z ≤ 3 * D.a (j + 1) → z ∈ D.Ω j
  amono : ∀ j, D.a j ≤ D.a (j + 1)

/-- The relation of the nonzero entries of `𝓔₁`. -/
def Rel (c c' : C) : Prop :=
  D.jc c' + 1 = D.jc c ∧ ∃ i, D.ends c i ∉ D.Ω (D.jc c) ∧ D.pos (D.yC c') ∈ D.Cube c i

variable {D}

/-- **A nonzero entry of `𝓔₁` satisfies the relation.** -/
theorem entry_rel (h : LayerHyp D) (E : C → C → R)
    (hloc : ∀ c c', D.Blk (D.yC c') ∩ D.Bset c = ∅ → E c c' = 0) (c c' : C)
    (hj : D.jc c' + 1 = D.jc c) (hE : E c c' ≠ 0) : Rel D c c' := by
  refine ⟨hj, ?_⟩
  have hne : (D.Blk (D.yC c') ∩ D.Bset c).Nonempty := by
    by_contra h0
    exact hE (hloc c c' (Set.not_nonempty_iff_eq_empty.1 h0))
  obtain ⟨z, hz1, hz2⟩ := hne
  have hzc : ∃ i, z ∈ D.Cube c i := by
    rcases h.Bsub c hz2 with h0 | h1
    · exact ⟨0, h0⟩
    · exact ⟨1, h1⟩
  obtain ⟨i, hzi⟩ := hzc
  by_cases hin : D.ends c i ∈ D.Ω (D.jc c)
  · exfalso
    obtain ⟨y, hcube, hsc⟩ := h.cube_in c i hin
    rw [hcube] at hzi
    have hy := h.disj _ _ ⟨z, hz1, hzi⟩
    have h1 : D.sc y = D.jc c' := by rw [← hy]; exact h.yC_sc c'
    omega
  · exact ⟨i, hin, (h.cube_out c i hin (D.yC c') ⟨z, hz1, hzi⟩).2⟩

/-- **`𝓔₁² = 0`.** -/
theorem E1_sq_zero' (h : LayerHyp D) (E : C → C → R)
    (hloc : ∀ c c', D.Blk (D.yC c') ∩ D.Bset c = ∅ → E c c' = 0) (c c'' : C) :
    ∑ c', (if D.jc c' + 1 = D.jc c then E c c' else 0) * (if D.jc c'' + 1 = D.jc c' then E c' c'' else 0) = 0 := by
  classical
  refine FunctionField2.E1_sq_zero (fun c c' => if D.jc c' + 1 = D.jc c then E c c' else 0) (Rel D) ?_ ?_ c c''
  · intro c c' hnot
    split_ifs with hj
    · by_contra hE
      exact hnot (entry_rel h E hloc c c' hj hE)
    · rfl
  · intro c c' c'' ⟨hj1, i, hi, hy⟩ ⟨hj2, i', hi', _⟩
    -- the chain contradicts the separation
    set j := D.jc c' with hjd
    have hc : D.jc c = j + 1 := hj1.symm
    refine FunctionField2.sep_contra (D.Ω (j + 1)) (D.Ω j) (aj := D.a (j + 1)) (aj1 := D.a j)
      (fun x hx z hz => h.sep j x hx z hz) (h.amono j) (e₁ := D.pos (D.yC c)) (y := D.pos (D.yC c'))
      (e₂ := D.ends c' i') ?_ ?_ ?_ hi'
    · rw [← hc]; exact h.yC_mem c
    · have h1 := h.len c i
      have h2 := h.rad c i _ hy
      rw [hc] at h1 h2
      have := dist_triangle (D.pos (D.yC c)) (D.ends c i) (D.pos (D.yC c'))
      linarith
    · exact h.len c' i'

end FunctionField3
end CoreLean

end
