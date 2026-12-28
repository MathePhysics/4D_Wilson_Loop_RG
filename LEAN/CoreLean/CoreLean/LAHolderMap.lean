module

public import CoreLean.NearDerivDecay
public import CoreLean.GridDom2
public import CoreLean.GridDG12
public import CoreLean.LAPairBoxGeom
public import CoreLean.LAHolderCorr

@[expose] public section

/-! # The Hölder numbers on a union of cubes under a grid map

BALABAN_CORE.tex, proof of `prop:activity-locality`, "The pairs": "the grid map carries the cubes of `π_{n+1}` in `X`,
the boxes, the gauge transformations, the forms, the norms, and the moduli". For a subset `W` of `X̂` the grid map is a
correspondence of `τ(W)` with `W` (`GridMap.corrImg`), and its inverse one of `W` with `τ(W)` (`GridMap.corrPre`). For a
union `X` of cubes of a side `(2h + 1)a₀` whose fine sites lie in `X̂`, and `X'` the union whose fine sites are their
images, the pairs whose box lies in `X'` are the images of those whose box lies in `X` (`pairBox_map_iff`), their
shortest paths lie in the boxes (`shortest_pairBox`), hence in the fine sites of the unions; so the Hölder numbers of
functions and configurations agreeing at the corresponding sites and bonds are equal (`holderOn_map`).
* `GridMap.corrImg`, `GridMap.preW`, `GridMap.preW_spec`, `GridMap.corrPre`, `abs_vma_le_d1`, `offs_bounds`,
  `box_small`, `holderOn_map`. -/

open Set
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies WalkBridge PartitionUnity WalkLocal Transports RetainedSmallField LatticePaths

variable {N : ℕ} {T T' : SeqDom} {n : ℕ} {X₀ : Set (Site (SequenceAverages.N0 T))}

/-- **The grid map as a correspondence of `τ(W)` with `W`**, for `W ⊂ X̂`. -/
def GridMap.corrImg (τ : GridMap T T' n X₀) (hN : 3 ≤ SequenceAverages.N0 T) (hN' : 3 ≤ SequenceAverages.N0 T')
    {W : Set (Site (SequenceAverages.N0 T))} (hW : W ⊆ X₀) : SiteCorr (S := T') (S' := T) (τ.map '' W) W where
  σ := τ.σ
  ψ := τ.map
  maps := fun x hx => ⟨x, hx, rfl⟩
  unit_step := fun μ x hx hxe => τ.map_add_unit hN hN' μ (hW hx) (hW hxe)
  vma := fun x x' hx hx' μ => τ.valMinAbs_sub (hW hx') (hW hx) μ

/-- The inverse of the grid map on `τ(W)`. -/
def GridMap.preW (τ : GridMap T T' n X₀) (W : Set (Site (SequenceAverages.N0 T))) (y : Site (SequenceAverages.N0 T')) :
    Site (SequenceAverages.N0 T) :=
  if h : ∃ x ∈ W, τ.map x = y then h.choose else 0

lemma GridMap.preW_spec (τ : GridMap T T' n X₀) {W : Set (Site (SequenceAverages.N0 T))}
    {y : Site (SequenceAverages.N0 T')} (hy : y ∈ τ.map '' W) : τ.preW W y ∈ W ∧ τ.map (τ.preW W y) = y := by
  have hy' : ∃ x ∈ W, τ.map x = y := hy
  unfold GridMap.preW
  rw [dif_pos hy']
  exact hy'.choose_spec

/-- **The inverse of the grid map as a correspondence of `W` with `τ(W)`**, for `W ⊂ X̂`. -/
def GridMap.corrPre (τ : GridMap T T' n X₀) (hN : 3 ≤ SequenceAverages.N0 T) (hN' : 3 ≤ SequenceAverages.N0 T')
    {W : Set (Site (SequenceAverages.N0 T))} (hW : W ⊆ X₀) : SiteCorr (S := T) (S' := T') W (τ.map '' W) where
  σ := τ.σ.symm
  ψ := τ.preW W
  maps := fun y hy => (τ.preW_spec hy).1
  unit_step := fun μ y hy hye => by
    obtain ⟨h1, h2⟩ := τ.preW_spec hy
    obtain ⟨h3, h4⟩ := τ.preW_spec hye
    exact τ.pre_add_unit hN hN' (hW h1) (hW h3) (τ.σ.symm μ) (by rw [h4, h2, Equiv.apply_symm_apply])
  vma := fun y y' hy hy' μ => by
    obtain ⟨h1, h2⟩ := τ.preW_spec hy
    obtain ⟨h3, h4⟩ := τ.preW_spec hy'
    rw [← τ.valMinAbs_sub (hW h3) (hW h1) (τ.σ.symm μ), h2, h4, Equiv.apply_symm_apply]

/-- `|vma(x'_ν − x_ν)| ≤ |x − x'|₁`. -/
lemma abs_vma_le_d1 {M : ℕ} [NeZero M] (x x' : Site M) (ν : Fin 4) :
    |(x' ν - x ν).valMinAbs| ≤ (Blocks.d1 x x' : ℤ) := by
  have h := Blocks.cd_le_d1 x x' ν
  unfold Blocks.cd at h
  rw [← neg_sub, ZMod.natAbs_valMinAbs_neg] at h
  rw [Int.abs_eq_natAbs]
  exact_mod_cast h

/-- The extreme coordinates of offsets in `{0, 1, 2}⁴`. -/
lemma offs_bounds {O : Finset (Fin 4 → ℤ)} (hO : O.Nonempty) (hOr : ∀ o ∈ O, ∀ κ, 0 ≤ o κ ∧ o κ ≤ 2) (ν : Fin 4) :
    0 ≤ O.inf' hO (fun o => o ν) ∧ O.inf' hO (fun o => o ν) ≤ 2 ∧ 0 ≤ O.sup' hO (fun o => o ν) ∧
      O.sup' hO (fun o => o ν) ≤ 2 := by
  obtain ⟨o₀, ho₀⟩ := hO
  refine ⟨Finset.le_inf' _ _ fun o ho => (hOr o ho ν).1, (Finset.inf'_le _ ho₀).trans (hOr o₀ ho₀ ν).2,
    (hOr o₀ ho₀ ν).1.trans (Finset.le_sup' (fun o => o ν) ho₀), Finset.sup'_le _ _ fun o ho => (hOr o ho ν).2⟩

/-- **The offsets of the box of a pair at a distance at most `L^j` are small**: `2|lo|, 2|hi| < N₀` when
`2(L^j + 3) < N₀`. -/
lemma box_small {M : ℕ} [NeZero M] {O : Finset (Fin 4 → ℤ)} (hO : O.Nonempty) (hOr : ∀ o ∈ O, ∀ κ, 0 ≤ o κ ∧ o κ ≤ 2)
    {x x' : Site M} {D : ℕ} (hd : Blocks.d1 x x' ≤ D) {K : ℤ} (hK : 2 * ((D : ℤ) + 3) < K) (ν : Fin 4) :
    2 * |min 0 (x' ν - x ν).valMinAbs + O.inf' hO (fun o => o ν)| < K ∧
      2 * |max 0 (x' ν - x ν).valMinAbs + O.sup' hO (fun o => o ν)| < K := by
  have h1 := abs_vma_le_d1 x x' ν
  have h2 : (Blocks.d1 x x' : ℤ) ≤ D := by exact_mod_cast hd
  obtain ⟨i1, i2, s1, s2⟩ := offs_bounds hO hOr ν
  rw [abs_le] at h1
  constructor
  · rw [twoAbs_lt_iff]
    rcases min_cases (0 : ℤ) (x' ν - x ν).valMinAbs with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> omega
  · rw [twoAbs_lt_iff]
    rcases max_cases (0 : ℤ) (x' ν - x ν).valMinAbs with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> omega

/-- **The Hölder numbers over the pairs whose box lies in a union of cubes are carried by a grid map** (see the
module documentation). -/
theorem holderOn_map (τ : GridMap T T' n X₀) (hN3 : 3 ≤ SequenceAverages.N0 T) (hN3' : 3 ≤ SequenceAverages.N0 T')
    (hLL : T'.L = T.L) {h : ℕ} {C : Set (Tor (ellT T.L T.mT))} {C' : Set (Tor (ellT T'.L T'.mT))}
    (hC : C ⊆ Lat (ellT T.L T.mT) (((2 * h + 1 : ℕ) : ℝ) * SequenceAverages.a0 T))
    (hC' : C' ⊆ Lat (ellT T'.L T'.mT) (((2 * h + 1 : ℕ) : ℝ) * SequenceAverages.a0 T'))
    (hFX : fineSet T (cubesOf T (((2 * h + 1 : ℕ) : ℝ) * SequenceAverages.a0 T) C) ⊆ X₀)
    (hFF : τ.map '' fineSet T (cubesOf T (((2 * h + 1 : ℕ) : ℝ) * SequenceAverages.a0 T) C) =
      fineSet T' (cubesOf T' (((2 * h + 1 : ℕ) : ℝ) * SequenceAverages.a0 T') C'))
    {ι : Type*} (O : ι → Finset (Fin 4 → ℤ)) (hO : ∀ i, (O i).Nonempty) (h0 : ∀ i, (0 : Fin 4 → ℤ) ∈ O i)
    (hOr : ∀ i, ∀ o ∈ O i, ∀ κ, 0 ≤ o κ ∧ o κ ≤ 2) (R : ι → Prop) (e : ι ≃ ι)
    (hRe : ∀ i, R (e i) ↔ R i)
    (hOe : ∀ i ν, (O (e i)).inf' (hO (e i)) (fun o => o (τ.σ ν)) = (O i).inf' (hO i) (fun o => o ν) ∧
      (O (e i)).sup' (hO (e i)) (fun o => o (τ.σ ν)) = (O i).sup' (hO i) (fun o => o ν)) (j : ℕ)
    (hN : 4 * (T.L ^ j + 2) < SequenceAverages.N0 T) (hN' : 4 * (T.L ^ j + 2) < SequenceAverages.N0 T')
    {U : Config N (SequenceAverages.N0 T)} {U' : Config N (SequenceAverages.N0 T')}
    (hU : ∀ μ y, y ∈ fineSet T (cubesOf T (((2 * h + 1 : ℕ) : ℝ) * SequenceAverages.a0 T) C) →
      y + CoreLean.unit _ μ ∈ fineSet T (cubesOf T (((2 * h + 1 : ℕ) : ℝ) * SequenceAverages.a0 T) C) →
      U' (τ.σ μ) (τ.map y) = U μ y)
    (β : ℝ) (f : ι → Site (SequenceAverages.N0 T) → Matrix (Fin N) (Fin N) ℂ)
    (f' : ι → Site (SequenceAverages.N0 T') → Matrix (Fin N) (Fin N) ℂ)
    (hf : ∀ i y, y ∈ fineSet T (cubesOf T (((2 * h + 1 : ℕ) : ℝ) * SequenceAverages.a0 T) C) →
      f' (e i) (τ.map y) = f i y) :
    holderNormOn T'.L j U' β f' (fun i y y' => R i ∧
        pairBox T' (O i) (hO i) y y' ⊆ cubesOf T' (((2 * h + 1 : ℕ) : ℝ) * SequenceAverages.a0 T') C') =
      holderNormOn T.L j U β f (fun i x x' => R i ∧
        pairBox T (O i) (hO i) x x' ⊆ cubesOf T (((2 * h + 1 : ℕ) : ℝ) * SequenceAverages.a0 T) C) := by
  set W := fineSet T (cubesOf T (((2 * h + 1 : ℕ) : ℝ) * SequenceAverages.a0 T) C) with hW_def
  have hNz : NeZero (SequenceAverages.N0 T) := ⟨by omega⟩
  have hNz' : NeZero (SequenceAverages.N0 T') := ⟨by omega⟩
  have hLj : T'.L ^ j = T.L ^ j := by rw [hLL]
  -- the smallness of the boxes
  have hsm : ∀ i (x x' : Site (SequenceAverages.N0 T)), Blocks.d1 x x' ≤ T.L ^ j → ∀ ν,
      2 * |min 0 (x' ν - x ν).valMinAbs + (O i).inf' (hO i) (fun o => o ν)| < (SequenceAverages.N0 T : ℤ) ∧
      2 * |max 0 (x' ν - x ν).valMinAbs + (O i).sup' (hO i) (fun o => o ν)| < (SequenceAverages.N0 T : ℤ) ∧
      2 * |min 0 (x' ν - x ν).valMinAbs + (O i).inf' (hO i) (fun o => o ν)| < (SequenceAverages.N0 T' : ℤ) ∧
      2 * |max 0 (x' ν - x ν).valMinAbs + (O i).sup' (hO i) (fun o => o ν)| < (SequenceAverages.N0 T' : ℤ) :=
    fun i x x' hd ν => by
      have k1 : 2 * (T.L ^ j + 3) < SequenceAverages.N0 T := by omega
      have k2 : 2 * (T.L ^ j + 3) < SequenceAverages.N0 T' := by omega
      obtain ⟨a, b⟩ := box_small (hO i) (hOr i) hd (K := (SequenceAverages.N0 T : ℤ)) (by exact_mod_cast k1) ν
      obtain ⟨c, d⟩ := box_small (hO i) (hOr i) hd (K := (SequenceAverages.N0 T' : ℤ)) (by exact_mod_cast k2) ν
      exact ⟨a, b, c, d⟩
  -- the pairs of the first setting give pairs of the second
  have hbox : ∀ i (x x' : Site (SequenceAverages.N0 T)), x ∈ X₀ → x' ∈ X₀ → Blocks.d1 x x' ≤ T.L ^ j →
      (pairBox T' (O (e i)) (hO (e i)) (τ.map x) (τ.map x') ⊆
        cubesOf T' (((2 * h + 1 : ℕ) : ℝ) * SequenceAverages.a0 T') C' ↔
      pairBox T (O i) (hO i) x x' ⊆ cubesOf T (((2 * h + 1 : ℕ) : ℝ) * SequenceAverages.a0 T) C) :=
    fun i x x' hx hx' hd => pairBox_map_iff τ hC hC' hFX hFF (hO i) (hO (e i)) (hOe i) hx hx' (hsm i x x' hd)
  refine holderNormOn_eq_of_sub ?_ ?_
  · -- the quotients of the second setting are those of the first, along the inverse
    refine SiteCorr.holderTermsOn_sub (τ.corrPre hN3 hN3' hFX) hLL e.symm j (fun μ y hy hye => ?_) β f f' _ _ ?_ ?_
    · obtain ⟨h1, h2⟩ := τ.preW_spec hy
      obtain ⟨h3, h4⟩ := τ.preW_spec hye
      have hs := (τ.corrPre hN3 hN3' hFX).unit_step μ y hy hye
      show U' μ y = U (τ.σ.symm μ) (τ.preW W y)
      have e : τ.preW W y + CoreLean.unit _ (τ.σ.symm μ) = τ.preW W (y + CoreLean.unit _ μ) := hs.symm
      rw [← hU (τ.σ.symm μ) _ h1 (by rw [e]; exact h3), h2, Equiv.apply_symm_apply]
    · rintro i' y y' ⟨hR, hP⟩ hd
      obtain ⟨i, rfl⟩ := e.surjective i'
      have hy : y ∈ τ.map '' W := by
        rw [hFF]; exact hP (left_mem_pairBox T' (hO (e i)) (h0 (e i)) y y')
      have hy' : y' ∈ τ.map '' W := by
        rw [hFF]; exact hP (right_mem_pairBox T' (hO (e i)) (h0 (e i)) y y')
      obtain ⟨h1, h2⟩ := τ.preW_spec hy
      obtain ⟨h3, h4⟩ := τ.preW_spec hy'
      have hd' : Blocks.d1 (τ.preW W y) (τ.preW W y') ≤ T.L ^ j := by
        have e1 : Blocks.d1 (τ.preW W y) (τ.preW W y') = Blocks.d1 y y' := (τ.corrPre hN3 hN3' hFX).d1_eq hy hy'
        rw [e1, ← hLj]; exact hd
      rw [Equiv.symm_apply_apply]
      refine ⟨hy, hy', ⟨(hRe i).1 hR, ?_⟩, ?_, ?_⟩
      · refine (hbox i _ _ (hFX h1) (hFX h3) hd').1 ?_
        rw [h2, h4]; exact hP
      · show f' (e i) y = f i (τ.preW W y)
        rw [← hf i _ h1, h2]
      · show f' (e i) y' = f i (τ.preW W y')
        rw [← hf i _ h3, h4]
    · rintro i y y' γ ⟨-, hP⟩ hd hγ b hb
      have hpath := shortest_pairBox T' (hO i) (h0 i) hγ (by rw [hLj] at hd; omega) b hb
      rw [hFF]
      exact ⟨hP hpath.1, hP hpath.2⟩
  · -- the quotients of the first setting are those of the second, along the grid map
    refine SiteCorr.holderTermsOn_sub (τ.corrImg hN3 hN3' hFX) hLL.symm e j (fun μ y hy hye => (hU μ y hy hye).symm)
      β f' f _ _ ?_ ?_
    · rintro i x x' ⟨hR, hP⟩ hd
      have hx : x ∈ W := hP (left_mem_pairBox T (hO i) (h0 i) x x')
      have hx' : x' ∈ W := hP (right_mem_pairBox T (hO i) (h0 i) x x')
      exact ⟨hx, hx', ⟨(hRe i).2 hR, (hbox i x x' (hFX hx) (hFX hx') hd).2 hP⟩, (hf i x hx).symm, (hf i x' hx').symm⟩
    · rintro i x x' γ ⟨-, hP⟩ hd hγ b hb
      have hpath := shortest_pairBox T (hO i) (h0 i) hγ (by omega) b hb
      exact ⟨hP hpath.1, hP hpath.2⟩

end GridMaps
end CoreLean
