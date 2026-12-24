/-
The local sequences of the cubes of the walks (BALABAN_CORE.tex, `def:walk-cubes`(ii) and the paragraph "The local
sequence is a sequence of domains" after it), in a form which serves every cube: a sequence of domains on the same
torus whose domain of the index `n` is the union of the cells of its grid (of the side `M'a_n`) which lie in a target
set, the target being a ball about a point `c` for `1 ≤ n < j`, a ball intersected with `Ω_j` for `n = j`, a ball
intersected with `Ω_{j+1}` for `n = j + 1`, and empty above.

At the sites of `T^{(0)}`, which do not lie on the boundaries of the cells (their sides are odd multiples of `a₀`),
these unions are the core's sets `Ω_n(X)`; as sets of the torus they are unions of cells, so that the condition
`cubes` of a sequence of domains holds by construction, and the separations follow from two facts on the unions of
cells (`cellUnion_subset`, `mem_cellUnion`) and the triangle inequality.

* `cellUnion`, `cellUnion_subset`, `mem_cellUnion`, `exists_out_of_not_mem_cellUnion`;
* `LocalSpec` (the data and the margins), `LocalSpec.toSeqDom`.
-/
module

public import CoreLean.SequencesTorus

@[expose] public section

open Set

noncomputable section

namespace CoreLean
namespace WalkLocal

open Lattices

variable {p : ℝ}

/-- The union of the cells of the grid of the side `s` which lie in `T`. -/
def cellUnion (s : ℝ) (T : Set (Tor p)) : Set (Tor p) := ⋃ g ∈ {g | g ∈ Lat p s ∧ cell s g ⊆ T}, cell s g

lemma cellUnion_subset (s : ℝ) (T : Set (Tor p)) : cellUnion s T ⊆ T := by
  intro z hz
  obtain ⟨g, ⟨-, hg⟩, hzg⟩ := mem_iUnion₂.1 hz
  exact hg hzg

/-- A point whose closed ball of the radius `s` lies in `T` lies in the union of the cells of side `s` in `T`. -/
lemma mem_cellUnion {s : ℝ} (hs : 0 < s) {T : Set (Tor p)} {z : Tor p} (hz : Metric.closedBall z s ⊆ T) :
    z ∈ cellUnion s T := by
  obtain ⟨g, hg, hzg⟩ := cells_cover (p := p) hs z
  refine mem_iUnion₂.2 ⟨g, ⟨hg, fun y hy => hz ?_⟩, hzg⟩
  rw [Metric.mem_closedBall, dist_eq_norm]
  have h1 := mem_cell.1 hy
  have h2 := mem_cell.1 hzg
  calc ‖y - z‖ = ‖(y - g) - (z - g)‖ := by congr 1; abel
    _ ≤ ‖y - g‖ + ‖z - g‖ := norm_sub_le _ _
    _ ≤ s := by linarith

lemma exists_out_of_not_mem_cellUnion {s : ℝ} (hs : 0 < s) {T : Set (Tor p)} {z : Tor p}
    (hz : z ∉ cellUnion s T) : ∃ y, ‖y - z‖ ≤ s ∧ y ∉ T := by
  by_contra h
  push_neg at h
  exact hz (mem_cellUnion hs fun y hy => h y (by rwa [Metric.mem_closedBall, dist_eq_norm] at hy))

/-! ### The local sequence -/

/-- **The data of a local sequence**: the index `j`, the centre `c`, the radii `ρ n` of the balls of the indices
`n ≤ j` and `ρ₁` of the index `j + 1`, the block size `M' = L^{m'}`, the separation `R'`, and the margins: the balls
shrink by `(R' + 2)M'a_n` from the index `n` to `n + 1`, and `(R' + 2)M' ≤ RM`. -/
structure LocalSpec (S : SeqDom) where
  j : ℕ
  hj : j ≤ S.k
  c : Tor (ellT S.L S.mT)
  ρ : ℕ → ℝ
  ρ1 : ℝ
  m' : ℕ
  hm' : m' ≤ S.mT
  R' : ℕ
  hR' : 1 ≤ R'
  hρ : ∀ n, n < j → ρ (n + 1) + ((R' + 2 : ℕ) : ℝ) * (((S.L ^ m' : ℕ) : ℝ) * sp S.L S.k n) ≤ ρ n
  hρ1 : ρ1 + ((R' + 2 : ℕ) : ℝ) * (((S.L ^ m' : ℕ) : ℝ) * sp S.L S.k j) ≤ ρ j
  hRj : ((R' + 2 : ℕ) : ℝ) * ((S.L ^ m' : ℕ) : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)

namespace LocalSpec

variable {S : SeqDom} (D : LocalSpec S)

/-- The side `M'a_n` of the grid of the index `n`. -/
def sl (n : ℕ) : ℝ := ((S.L ^ D.m' : ℕ) : ℝ) * sp S.L S.k n

lemma sl_pos (n : ℕ) : 0 < D.sl n := by
  have := sp_pos (k := S.k) S.Lpos n
  have : (0 : ℝ) < ((S.L ^ D.m' : ℕ) : ℝ) := by exact_mod_cast pow_pos S.Lpos _
  unfold sl; positivity

/-- The target set of the index `n`. -/
def tgt (n : ℕ) : Set (Tor (ellT S.L S.mT)) :=
  if n < D.j then Metric.closedBall D.c (D.ρ n)
  else if n = D.j then Metric.closedBall D.c (D.ρ D.j) ∩ S.Ω D.j
  else if n = D.j + 1 then Metric.closedBall D.c D.ρ1 ∩ S.Ω (D.j + 1) else ∅

/-- The domain of the index `n`: the torus for `n = 0`, the union of the cells of the grid in the target otherwise. -/
def Ωl (n : ℕ) : Set (Tor (ellT S.L S.mT)) := if n = 0 then univ else cellUnion (D.sl n) (D.tgt n)

lemma tgt_lt {n : ℕ} (h : n < D.j) : D.tgt n = Metric.closedBall D.c (D.ρ n) := by simp [tgt, h]

lemma tgt_eq : D.tgt D.j = Metric.closedBall D.c (D.ρ D.j) ∩ S.Ω D.j := by simp [tgt]

lemma tgt_succ : D.tgt (D.j + 1) = Metric.closedBall D.c D.ρ1 ∩ S.Ω (D.j + 1) := by simp [tgt]

lemma tgt_gt {n : ℕ} (h : D.j + 1 < n) : D.tgt n = ∅ := by
  simp [tgt, show ¬ n < D.j by omega, show n ≠ D.j by omega, show n ≠ D.j + 1 by omega]

lemma Ωl_of_ne {n : ℕ} (h : n ≠ 0) : D.Ωl n = cellUnion (D.sl n) (D.tgt n) := by simp [Ωl, h]

lemma Ωl_subset_tgt {n : ℕ} (h : n ≠ 0) : D.Ωl n ⊆ D.tgt n := by
  rw [D.Ωl_of_ne h]; exact cellUnion_subset _ _

lemma dist_le_of_close {y z c : Tor (ellT S.L S.mT)} {s r : ℝ} (hyz : ‖y - z‖ ≤ s) (hz : dist z c ≤ r) :
    dist y c ≤ s + r := by
  calc dist y c ≤ dist y z + dist z c := dist_triangle _ _ _
    _ ≤ s + r := by rw [dist_eq_norm]; linarith

/-- The step of the separation: from the index `n` to `n + 1` the points leave the domain of the index `n` only
at the distance `(R' + 1)M'a_n` from the domain of the index `n + 1`. -/
lemma sep_bound {n : ℕ} (hn1 : 1 ≤ n) (hnk : n < S.k) {z w : Tor (ellT S.L S.mT)} (hz : z ∉ D.Ωl n)
    (hw : w ∈ D.Ωl (n + 1)) : ((D.R' + 1 : ℕ) : ℝ) * D.sl n ≤ dist z w := by
  rw [D.Ωl_of_ne (by omega)] at hz
  obtain ⟨y, hyz, hy⟩ := exists_out_of_not_mem_cellUnion (D.sl_pos n) hz
  have hw' := D.Ωl_subset_tgt (by omega) hw
  have hsl := D.sl_pos n
  have hR2 : ((D.R' + 2 : ℕ) : ℝ) = ((D.R' + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
  have key : ∀ r, dist y D.c > D.ρ n → dist w D.c ≤ r → r + ((D.R' + 2 : ℕ) : ℝ) * D.sl n ≤ D.ρ n →
      ((D.R' + 1 : ℕ) : ℝ) * D.sl n ≤ dist z w := fun r hy hw hr => by
    have h1 : dist y D.c ≤ dist y z + dist z w + dist w D.c := by
      calc dist y D.c ≤ dist y z + dist z D.c := dist_triangle _ _ _
        _ ≤ dist y z + (dist z w + dist w D.c) := by gcongr; exact dist_triangle _ _ _
        _ = _ := by ring
    rw [dist_eq_norm y z] at h1
    rw [hR2] at hr
    nlinarith
  rcases lt_trichotomy (n + 1) D.j with h | h | h
  · -- `n + 1 < j`
    rw [D.tgt_lt (by omega)] at hy
    rw [D.tgt_lt h] at hw'
    exact key (D.ρ (n + 1)) (by simpa using hy) hw' (D.hρ n (by omega))
  · -- `n + 1 = j`
    rw [D.tgt_lt (by omega)] at hy
    rw [h, D.tgt_eq] at hw'
    exact key (D.ρ D.j) (by simpa using hy) hw'.1 (by have := D.hρ n (by omega); rwa [h] at this)
  · rcases Nat.lt_or_ge D.j n with h' | h'
    · -- `n > j`: the domain of the index `n + 1` is empty
      rw [D.tgt_gt (by omega)] at hw'; exact hw'.elim
    · -- `n = j`
      have hnj : n = D.j := by omega
      have e1 : D.tgt n = Metric.closedBall D.c (D.ρ n) ∩ S.Ω n := by rw [hnj]; exact D.tgt_eq
      have e2 : D.tgt (n + 1) = Metric.closedBall D.c D.ρ1 ∩ S.Ω (n + 1) := by rw [hnj]; exact D.tgt_succ
      have e3 : D.ρ1 + ((D.R' + 2 : ℕ) : ℝ) * D.sl n ≤ D.ρ n := by rw [hnj]; exact D.hρ1
      rw [e1] at hy
      rw [e2] at hw'
      by_cases hyb : y ∈ Metric.closedBall D.c (D.ρ n)
      · have hyΩ : y ∉ S.Ω n := fun h => hy ⟨hyb, h⟩
        have hs := S.sep n hn1 hnk ⟨y, hyΩ⟩ ⟨w, hw'.2⟩
        have hd := setDist_le (A := (S.Ω n)ᶜ) (B := S.Ω (n + 1)) hyΩ hw'.2
        have hRj := D.hRj
        have hsp := sp_pos (k := S.k) S.Lpos n
        have hzw : dist y w ≤ ‖y - z‖ + dist z w := by
          rw [← dist_eq_norm]; exact dist_triangle _ _ _
        have h3 : ((D.R' + 2 : ℕ) : ℝ) * D.sl n ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k n := by
          unfold sl; rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hRj hsp.le
        rw [hR2] at h3
        linarith
      · exact key D.ρ1 (by simpa using hyb) hw'.1 e3

/-- **The local sequence is a sequence of domains** with the block size `M' = L^{m'}` and the separation `R'`. -/
@[reducible] def toSeqDom : SeqDom where
  L := S.L
  L_odd := S.L_odd
  three_le_L := S.three_le_L
  k := S.k
  mT := S.mT
  one_le_mT := S.one_le_mT
  mM := D.m'
  mM_le := D.hm'
  R := D.R'
  one_le_R := D.hR'
  Ω := D.Ωl
  Ω_zero := by simp [Ωl]
  Ω_succ n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · simp [Ωl]
    intro z hz
    have hzt := D.Ωl_subset_tgt (by omega) hz
    rw [D.Ωl_of_ne (by omega)]
    refine mem_cellUnion (D.sl_pos n) fun y hy => ?_
    have hyz : ‖y - z‖ ≤ D.sl n := by rwa [Metric.mem_closedBall, dist_eq_norm] at hy
    have hsl := D.sl_pos n
    have hR2 : (1 : ℝ) ≤ ((D.R' + 2 : ℕ) : ℝ) := by norm_cast; omega
    rcases lt_trichotomy (n + 1) D.j with h | h | h
    · rw [D.tgt_lt h] at hzt
      rw [D.tgt_lt (by omega), Metric.mem_closedBall]
      have h1 : D.ρ (n + 1) + ((D.R' + 2 : ℕ) : ℝ) * D.sl n ≤ D.ρ n := D.hρ n (by omega)
      have := dist_le_of_close hyz (Metric.mem_closedBall.1 hzt)
      nlinarith
    · rw [h, D.tgt_eq] at hzt
      rw [D.tgt_lt (by omega), Metric.mem_closedBall]
      have h1 : D.ρ (n + 1) + ((D.R' + 2 : ℕ) : ℝ) * D.sl n ≤ D.ρ n := D.hρ n (by omega)
      rw [h] at h1
      have := dist_le_of_close hyz (Metric.mem_closedBall.1 hzt.1)
      nlinarith
    · rcases Nat.lt_or_ge D.j n with h' | h'
      · rw [D.tgt_gt (by omega)] at hzt; exact hzt.elim
      · have hnj : n = D.j := by omega
        subst hnj
        rw [D.tgt_succ] at hzt
        rw [D.tgt_eq]
        refine ⟨?_, ?_⟩
        · rw [Metric.mem_closedBall]
          have h1 : D.ρ1 + ((D.R' + 2 : ℕ) : ℝ) * D.sl D.j ≤ D.ρ D.j := D.hρ1
          have := dist_le_of_close hyz (Metric.mem_closedBall.1 hzt.1)
          nlinarith
        · by_contra hyΩ
          rcases Nat.lt_or_ge D.j S.k with hk | hk
          · have hs := S.sep D.j (by omega) hk ⟨y, hyΩ⟩ ⟨z, hzt.2⟩
            have hd := setDist_le (A := (S.Ω D.j)ᶜ) (B := S.Ω (D.j + 1)) hyΩ hzt.2
            have hRj := D.hRj
            have hsp := sp_pos (k := S.k) S.Lpos D.j
            have h3 : ((D.R' + 2 : ℕ) : ℝ) * D.sl D.j ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k D.j := by
              unfold sl; rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hRj hsp.le
            rw [dist_eq_norm] at hd
            nlinarith
          · have := hzt.2
            rw [S.Ω_top (D.j + 1) (by omega)] at this
            exact this
  Ω_top n hn := by
    rw [D.Ωl_of_ne (by omega)]
    refine eq_empty_of_subset_empty ((cellUnion_subset _ _).trans ?_)
    have hj := D.hj
    rcases lt_trichotomy n (D.j + 1) with h | h | h
    · omega
    · subst h; rw [D.tgt_succ, S.Ω_top (D.j + 1) hn, inter_empty]
    · rw [D.tgt_gt h]
  cubes n h1 h2 := by
    refine ⟨{g | g ∈ Lat (ellT S.L S.mT) (D.sl n) ∧ cell (D.sl n) g ⊆ D.tgt n}, fun g hg => hg.1, ?_⟩
    show D.Ωl n = _
    rw [D.Ωl_of_ne (by omega)]
    rfl
  sep n h1 h2 hne1 hne2 := by
    obtain ⟨z0, hz0⟩ := hne1
    obtain ⟨w0, hw0⟩ := hne2
    have hb : ∀ d ∈ {d | ∃ x ∈ (D.Ωl n)ᶜ, ∃ y ∈ D.Ωl (n + 1), d = dist x y}, ((D.R' + 1 : ℕ) : ℝ) * D.sl n ≤ d := by
      rintro d ⟨x, hx, y, hy, rfl⟩
      exact D.sep_bound h1 h2 hx hy
    have hle : ((D.R' + 1 : ℕ) : ℝ) * D.sl n ≤ setDist (D.Ωl n)ᶜ (D.Ωl (n + 1)) :=
      le_csInf ⟨_, z0, hz0, w0, hw0, rfl⟩ hb
    have hsl := D.sl_pos n
    show ((D.R' * S.L ^ D.m' : ℕ) : ℝ) * sp S.L S.k n < setDist (D.Ωl n)ᶜ (D.Ωl (n + 1))
    have e : ((D.R' * S.L ^ D.m' : ℕ) : ℝ) * sp S.L S.k n = (D.R' : ℝ) * D.sl n := by unfold sl; push_cast; ring
    rw [e]
    have : (D.R' : ℝ) * D.sl n < ((D.R' + 1 : ℕ) : ℝ) * D.sl n := by push_cast; nlinarith
    linarith

end LocalSpec

end WalkLocal
end CoreLean

end
