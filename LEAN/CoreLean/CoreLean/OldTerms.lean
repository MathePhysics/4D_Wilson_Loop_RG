module

public import CoreLean.NearDerivComp
public import CoreLean.ScaleZetaFactors
public import CoreLean.NearActionTerm

@[expose] public section

/-! # `def:old-terms` and `lem:term-geometry`(i)–(iii)

BALABAN_CORE.tex (`959793639893`), `def:old-terms`, the remark after it, and `lem:term-geometry`(i)–(iii) with their
proofs.

The data of the old terms which the geometry uses (`OldTermData`): the unions `Λ_j` of cubes of `π_j` with
`Ω_{j+1} ⊂ Λ_j ⊂ Ω_j`, the sets `𝒵_j ⊂ T^{(j)} ∩ Λ_j` containing the points of `T^{(j)} ∩ Ω_{j+1}`, the functions
`φ_j` with values in `[0, 1]`, vanishing outside `Λ_j` and equal to `1` on `Ω_{j+1}`, and the integer `N_t`. The
families `𝐄^{(j)}` and the numbers `β_j` of the definition enter the values of the terms only (`lem:box-function` on).

* `OldTerm`, `OldTerm.Mem`, `OldTerm.set`, `OldTerm.scale`: the triples `(j, X, z)` and the pairs `(j, z)` of `𝒯`, and
  the set `X_τ` (`X`, respectively the cube of the side `2a_j` about `z`, the support of `h^{(j)}_z`);
* `Zl`: `Z^{(l)}_X`, the union of the cubes of `π_{l−1}` whose interiors meet `X` and of those which touch one of
  them; `level`: `λ(X)`, the largest `l ⩽ n + 1` with `b_l = 0` on `Z^{(l)}_X` (`0` if there is none);
  `TreatedByBox`, `box`;
* `term_geometry_i`, `term_geometry_ii`, `term_geometry_iii`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex StepCubes RetainedVariational

variable (S : SeqDom)

/-- **The data of the old terms** which their geometry uses (see the module documentation). -/
structure OldTermData (n : ℕ) where
  Λ : ℕ → Set (Tor (ellT S.L S.mT))
  Λ_sub : ∀ j, 1 ≤ j → j ≤ n → S.Ω (j + 1) ⊆ Λ j ∧ Λ j ⊆ S.Ω j
  Zs : ℕ → Set (Tor (ellT S.L S.mT))
  Zs_sub : ∀ j, Zs j ⊆ S.TL j ∩ Λ j
  Zs_contains : ∀ j, S.TL j ∩ S.Ω (j + 1) ⊆ Zs j
  φ : ℕ → Site (SequenceAverages.N0 S) → ℝ
  φ_mem : ∀ j x, 0 ≤ φ j x ∧ φ j x ≤ 1
  φ_out : ∀ j x, S.ef x ∉ Λ j → φ j x = 0
  φ_one : ∀ j x, S.ef x ∈ S.Ω (j + 1) → φ j x = 1
  Nt : ℕ

/-- The old terms: the triples `(j, X, z)` and the pairs `(j, z)`. -/
inductive OldTerm
  | triple (j : ℕ) (X : Set (Tor (ellT S.L S.mT))) (z : Tor (ellT S.L S.mT))
  | pair (j : ℕ) (z : Site (SequenceAverages.N0 S))

variable {S}

/-- **The index set `𝒯`.** -/
def OldTerm.Mem {n : ℕ} (D : OldTermData S n) : OldTerm S → Prop
  | .triple j X z => 1 ≤ j ∧ j ≤ n ∧ z ∈ D.Zs j ∧ IsLocDomain S j X ∧ z ∈ X ∧ X ⊆ D.Λ j
  | .pair j z => 1 ≤ j ∧ j ≤ n ∧ Blocks.InLat S.L j z ∧ ∃ x, D.φ j x * hBase S.L j z x ≠ 0

/-- **The set `X_τ`** of a term. -/
def OldTerm.set : OldTerm S → Set (Tor (ellT S.L S.mT))
  | .triple _ X _ => X
  | .pair j z => cell (2 * sp S.L S.k j) (S.ef z)

/-- The scale of a term. -/
def OldTerm.scale : OldTerm S → ℕ
  | .triple j _ _ => j
  | .pair j _ => j

variable (S)

/-- **`Z^{(l)}_X`**: the union of the cubes of `π_{l−1}` (of the side `s = Ma_{l−1}` about the points of the lattice of
spacing `s`) whose interiors meet `X`, and of the cubes of `π_{l−1}` which touch one of these. -/
def Zl (l : ℕ) (X : Set (Tor (ellT S.L S.mT))) : Set (Tor (ellT S.L S.mT)) :=
  {y | ∃ c ∈ Lat (ellT S.L S.mT) (stepSide S (l - 1)), ‖y - c‖ ≤ stepSide S (l - 1) / 2 ∧
    ∃ c' ∈ Lat (ellT S.L S.mT) (stepSide S (l - 1)), ‖c - c'‖ ≤ stepSide S (l - 1) ∧
      ∃ x ∈ X, ‖x - c'‖ < stepSide S (l - 1) / 2}

open Classical in
/-- **The level `λ(X)`**: the largest `l ⩽ n + 1` for which `b_l` vanishes on `Z^{(l)}_X`, and `0` if there is none. -/
def level (n : ℕ) (X : Set (Tor (ellT S.L S.mT))) : ℕ :=
  Nat.findGreatest (fun l => 1 ≤ l ∧ ∀ y ∈ Zl S l X, badFn S (l - 1) y = 0) (n + 1)

/-- **A term treated by its box**: `λ(X_τ) ⩾ j + 1 + N_t` and the `ℓ^∞`-diameter of `X_τ` is at most `Ma_{λ−1}`. -/
def TreatedByBox {n : ℕ} (D : OldTermData S n) (τ : OldTerm S) : Prop :=
  τ.scale + 1 + D.Nt ≤ level S n τ.set ∧
    ∀ x ∈ τ.set, ∀ y ∈ τ.set, ‖x - y‖ ≤ stepSide S (level S n τ.set - 1)

/-- **The box `Z_τ = Z^{(λ)}_{X_τ}`.** -/
def box (n : ℕ) (τ : OldTerm S) : Set (Tor (ellT S.L S.mT)) := Zl S (level S n τ.set) τ.set

variable {S}

/-- A point of `Z^{(l)}_X` is within `2Ma_{l−1}` of a point of `X`. -/
lemma Zl_near {l : ℕ} {X : Set (Tor (ellT S.L S.mT))} {y : Tor (ellT S.L S.mT)} (hy : y ∈ Zl S l X) :
    ∃ x ∈ X, ‖y - x‖ < 2 * stepSide S (l - 1) := by
  obtain ⟨c, -, h1, c', -, h2, x, hx, h3⟩ := hy
  refine ⟨x, hx, ?_⟩
  have e : y - x = (y - c) + (c - c') - (x - c') := by abel
  have t1 := norm_sub_le ((y - c) + (c - c')) (x - c')
  have t2 := norm_add_le (y - c) (c - c')
  rw [e]
  linarith

/-- The level is at most `n + 1`; if it is positive, `b_λ` vanishes on `Z^{(λ)}_X`. -/
lemma level_spec (n : ℕ) (X : Set (Tor (ellT S.L S.mT))) :
    level S n X ≤ n + 1 ∧ (1 ≤ level S n X → ∀ y ∈ Zl S (level S n X) X, badFn S (level S n X - 1) y = 0) := by
  classical
  refine ⟨Nat.findGreatest_le _, fun h1 => ?_⟩
  exact (Nat.findGreatest_of_ne_zero (P := fun l => 1 ≤ l ∧ ∀ y ∈ Zl S l X, badFn S (l - 1) y = 0)
    (n := n + 1) rfl (by unfold level at h1; omega)).2

/-- A level `l ⩽ n + 1` at which `b_l` vanishes on `Z^{(l)}_X` is at most the level. -/
lemma le_level {n l : ℕ} (hl1 : 1 ≤ l) (hln : l ≤ n + 1) {X : Set (Tor (ellT S.L S.mT))}
    (h : ∀ y ∈ Zl S l X, badFn S (l - 1) y = 0) : l ≤ level S n X := by
  classical
  exact Nat.le_findGreatest hln ⟨hl1, h⟩

/-- `□^{∼m'}` of a cube at scale `m` is the cube of the radius `(m' + 1)Ma_m` about `y_□`. -/
lemma mem_tilde_iff {m : ℕ} (hm : m ≤ S.k) (k : Fin 4 → Fin (stepQ S m)) (m' : ℕ) {w : Tor (ellT S.L S.mT)} :
    w ∈ tildeIter S (gridSide S (S.L ^ S.mM) m) m' (stepCube S m k) ↔
      ‖w - cornerPt S m k‖ ≤ (m' + 1) * stepSide S m := by
  rw [tildeIter_stepCube S hm k m', mem_cell]
  push_cast
  constructor <;> intro h <;> linarith

/-- **`lem:term-geometry`(i)**: if `ζ_□` does not vanish identically, then `□₀ ⊂ Ω_{l}` and `□₀ ∩ Ω_{l+2} = ∅`
(`l = m + 1`). -/
theorem term_geometry_i {n : ℕ} (hn : n + 1 ≤ S.k) (hR : 27 ≤ S.R) (hΩ : S.Ω (n + 2) = ∅)
    (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (stepQ S m) // IsGood S m k})
    (h : ∃ y, seqZeta S n (some ⟨m, k⟩) y ≠ 0) :
    cube0 S m k.1 ⊆ S.Ω ((m : ℕ) + 1) ∧ cube0 S m k.1 ∩ S.Ω ((m : ℕ) + 3) = ∅ := by
  have hm : (m : ℕ) ≤ S.k := by omega
  have hs := stepSide_pos S m
  obtain ⟨y, hy⟩ := h
  obtain ⟨hnear, -, hfar', -⟩ := scale_partition_iii hn hR hΩ m k hy
  have hc0 : ∀ w ∈ cube0 S m k.1, ‖w - cornerPt S m k.1‖ ≤ 6 * stepSide S m := fun w hw => by
    rw [cube0_eq_cell S hm k.1, mem_cell] at hw; linarith
  refine ⟨fun w hw => k.2 ((mem_cube8 hm k.1).2 ((hc0 w hw).trans (by linarith))), ?_⟩
  rw [Set.eq_empty_iff_forall_notMem]
  rintro x' ⟨hx', hxΩ⟩
  -- `Ω_{m+3}` is empty unless `m + 3 ⩽ n + 1`
  have hm3 : (m : ℕ) + 3 ≤ n + 1 := by
    by_contra hlt; push Not at hlt
    have hsub : S.Ω ((m : ℕ) + 3) ⊆ S.Ω (n + 2) := by
      have : ∀ a b : ℕ, a ≤ b → S.Ω b ⊆ S.Ω a := fun a b hab => by
        induction b, hab using Nat.le_induction with
        | base => exact subset_rfl
        | succ b _ ih => exact (S.Ω_succ b).trans ih
      exact this _ _ (by omega)
    rw [hΩ] at hsub; exact hsub hxΩ
  obtain ⟨w, hw, hwd⟩ := hfar' ((m : ℕ) + 1) (by omega) (by omega)
  have hsep := sep_point (S := S) (j := (m : ℕ) + 2) (by omega) (by omega) hxΩ hw
  have h1 := hc0 x' hx'
  have hxy : ‖x' - y‖ < 7 * stepSide S m := by
    have e : x' - y = (x' - cornerPt S m k.1) - (y - cornerPt S m k.1) := by abel
    rw [e]; exact (norm_sub_le _ _).trans_lt (by linarith)
  have hxw : ‖x' - w‖ ≤ ‖x' - y‖ + ‖y - w‖ := by
    have e : x' - w = (x' - y) + (y - w) := by abel
    rw [e]; exact norm_add_le _ _
  -- `RMa_{m+2} = RL²s ⩾ 27L²s > 7s + 10Ls`
  have hL : (3 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L
  have hR27 : (27 : ℝ) ≤ S.R := by exact_mod_cast hR
  have e1 : stepSide S ((m : ℕ) + 1) = S.L * stepSide S m := by rw [stepSide_add]; ring
  have e2 : ((S.R * S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k ((m : ℕ) + 2) = S.R * (S.L ^ 2 * stepSide S m) := by
    have h2 := stepSide_add (S := S) (m : ℕ) 2
    have e : ((S.R * S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k ((m : ℕ) + 2) = S.R * stepSide S ((m : ℕ) + 2) := by
      unfold stepSide; push_cast; ring
    rw [e, h2]
  rw [e2] at hsep
  rw [e1] at hwd
  have hLs : 0 ≤ S.L * stepSide S m := by positivity
  nlinarith [mul_le_mul_of_nonneg_right hR27 (show (0 : ℝ) ≤ S.L ^ 2 * stepSide S m by positivity)]

/-- **`lem:term-geometry`(ii)**: for `1 ⩽ j ⩽ l − 1 = m`, the domains `X ⊂ □^{∼2}` with their points of `T^{(j)}`, and
the points `z` of `T^{(j)}` whose support of `h_z` lies in `□^{∼2}`, are terms, with `φ_j = 1` on the support. -/
theorem term_geometry_ii {n : ℕ} (hn : n ≤ S.k) (D : OldTermData S n) (m : ℕ) (hmn : m ≤ n)
    (k : Fin 4 → Fin (stepQ S m)) (hk : IsGood S m k) {j : ℕ} (hj1 : 1 ≤ j) (hjm : j ≤ m) :
    (∀ X z, IsLocDomain S j X → X ⊆ tildeIter S (gridSide S (S.L ^ S.mM) m) 2 (stepCube S m k) →
      z ∈ S.TL j → z ∈ X → (OldTerm.triple j X z).Mem D) ∧
    ∀ z : Site (SequenceAverages.N0 S), Blocks.InLat S.L j z →
      (OldTerm.pair (S := S) j z).set ⊆ tildeIter S (gridSide S (S.L ^ S.mM) m) 2 (stepCube S m k) →
      (OldTerm.pair j z).Mem D ∧ ∀ x, S.ef x ∈ (OldTerm.pair (S := S) j z).set → D.φ j x = 1 := by
  have hm : m ≤ S.k := hmn.trans hn
  have hjn : j ≤ n := hjm.trans hmn
  -- `□^{∼2} ⊂ Ω_{m+1} ⊂ Ω_{j+1} ⊂ Λ_j`
  have h2Ω : tildeIter S (gridSide S (S.L ^ S.mM) m) 2 (stepCube S m k) ⊆ S.Ω (j + 1) := fun w hw => by
    have h8 : w ∈ cube8 S m k := (mem_cube8 hm k).2 (by
      have hw2 := (mem_tilde_iff hm k 2).1 hw; have := stepSide_pos S m; push_cast at hw2; linarith)
    have hΩ : S.Ω (m + 1) ⊆ S.Ω (j + 1) := by
      have : ∀ a b : ℕ, a ≤ b → S.Ω b ⊆ S.Ω a := fun a b hab => by
        induction b, hab using Nat.le_induction with
        | base => exact subset_rfl
        | succ b _ ih => exact (S.Ω_succ b).trans ih
      exact this _ _ (by omega)
    exact hΩ (hk h8)
  have hΛ := (D.Λ_sub j hj1 hjn).1
  refine ⟨fun X z hX hX2 hz hzX => ⟨hj1, hjn, D.Zs_contains j ⟨hz, h2Ω (hX2 hzX)⟩, hX, hzX,
    fun w hw => hΛ (h2Ω (hX2 hw))⟩, fun z hz hsupp => ?_⟩
  have hz2 : S.ef z ∈ S.Ω (j + 1) := h2Ω (hsupp (by
    show S.ef z ∈ cell (2 * sp S.L S.k j) (S.ef z)
    rw [mem_cell, sub_self, norm_zero]; have := Lattices.sp_pos (k := S.k) S.Lpos j; positivity))
  have hφ1 : ∀ x, S.ef x ∈ (OldTerm.pair (S := S) j z).set → D.φ j x = 1 := fun x hx =>
    D.φ_one j x (h2Ω (hsupp hx))
  refine ⟨⟨hj1, hjn, hz, z, ?_⟩, hφ1⟩
  rw [D.φ_one j z hz2, one_mul]
  unfold hBase
  refine Finset.prod_ne_zero_iff.2 fun μ _ => ?_
  simp [Blocks.cd]

/-- **`lem:term-geometry`(iii)**: a nonempty `X ⊂ □^{∼2}` has `λ(X) ⩾ l − 1 = m`, and if `λ(X) > l`, then `ζ_□`
vanishes on `Z^{(λ(X))}_X`. -/
theorem term_geometry_iii {n : ℕ} (hn : n + 1 ≤ S.k) (hR : 27 ≤ S.R)
    (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (stepQ S m) // IsGood S m k}) {X : Set (Tor (ellT S.L S.mT))}
    (hX : X ⊆ tildeIter S (gridSide S (S.L ^ S.mM) m) 2 (stepCube S m k.1)) :
    (m : ℕ) ≤ level S n X ∧
      ((m : ℕ) + 1 < level S n X → ∀ y ∈ Zl S (level S n X) X, seqZeta S n (some ⟨m, k⟩) y = 0) := by
  have hm : (m : ℕ) ≤ S.k := by omega
  have hs := stepSide_pos S m
  obtain ⟨hlev, hspec⟩ := level_spec (S := S) n X
  refine ⟨?_, fun hgt y hy => ?_⟩
  · -- `b_m` vanishes on `Z^{(m)}_X` for `m ⩾ 1`
    rcases Nat.eq_zero_or_pos (m : ℕ) with h0 | hpos
    · rw [h0]; exact Nat.zero_le _
    refine le_level (by omega) (by omega) fun y hy => ?_
    obtain ⟨m₀, hm₀⟩ : ∃ m₀, (m : ℕ) = m₀ + 1 := ⟨(m : ℕ) - 1, by omega⟩
    have hm1 : (m : ℕ) - 1 ≤ S.k := by omega
    refine scale_partition_ii_zero hm1 fun w hw => ?_
    obtain ⟨x, hx, hyx⟩ := Zl_near hy
    have hx8 : x ∈ cube8 S m k.1 := (mem_cube8 hm k.1).2 (by
      have := (mem_tilde_iff hm k.1 2).1 (hX hx); push_cast at this; linarith)
    have hxΩ : x ∈ S.Ω ((m : ℕ) + 1) := k.2 hx8
    have hw' : w ∉ S.Ω (m : ℕ) := by
      have e : (m : ℕ) - 1 + 1 = (m : ℕ) := by rw [hm₀]; rfl
      rw [e] at hw; exact hw
    have hsep := sep_point (S := S) (j := (m : ℕ)) (by omega) (by omega) hxΩ hw'
    have e1 : stepSide S (m : ℕ) = S.L * stepSide S ((m : ℕ) - 1) := by
      have := stepSide_add (S := S) ((m : ℕ) - 1) 1
      have e : (m : ℕ) - 1 + 1 = (m : ℕ) := by rw [hm₀]; rfl
      rw [e] at this; rw [this]; ring
    have e2 : ((S.R * S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k (m : ℕ) = S.R * stepSide S m := by
      unfold stepSide; push_cast; ring
    rw [e2, e1] at hsep
    have htri : ‖x - w‖ ≤ ‖y - w‖ + ‖y - x‖ := by
      have e : x - w = (y - w) - (y - x) := by abel
      rw [e]; exact norm_sub_le _ _
    have hL : (3 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L
    have hR27 : (27 : ℝ) ≤ S.R := by exact_mod_cast hR
    have hs1 := stepSide_pos S ((m : ℕ) - 1)
    nlinarith [mul_le_mul_of_nonneg_right hR27 (show (0 : ℝ) ≤ S.L * stepSide S ((m : ℕ) - 1) by positivity)]
  · -- the factor `b_λ` of `ζ_□`, `m + 1 < λ ⩽ n + 1`
    have hb := hspec (by omega) y hy
    show scaleZeta S m k.1 y * ∏ m' ∈ Finset.Ioc (m : ℕ) n, badFn S m' y = 0
    rw [Finset.prod_eq_zero (i := level S n X - 1) (Finset.mem_Ioc.2 ⟨by omega, by omega⟩) hb, mul_zero]

end RetainedSmallField
end CoreLean

end
