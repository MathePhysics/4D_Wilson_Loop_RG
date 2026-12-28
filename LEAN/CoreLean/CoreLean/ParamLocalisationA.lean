module

public import CoreLean.NearDerivComp
public import CoreLean.WalkConn
public import CoreLean.DetSetup
public import Mathlib.Tactic.Monotonicity.Lemmas
public import Mathlib.MeasureTheory.Integral.TorusIntegral
public import Mathlib.Topology.Algebra.Star.Unitary

@[expose] public section

/-!
# `eq:parameter-localisation`, A: the cells of an enlarged cube are joined through its cells

The cells of the grid of side `a = M'a_n` (`M' = L^m`, an odd multiple of `a₀`) which contain a site of a cube
`□̃^r` are joined by steps `± a` in one coordinate through cells which contain a site of `□̃^r`
(`enl_cells_reach`). The cube `□̃^r` is the set of sites in the closed ball of radius `ρ = (r + 1)s_M - a₀/2` about its
centre, whose faces lie on the fine lattice (`mem_enl_iff_ball`); a cell which meets this ball contains a site of the
ball (`cell_ball_site`: in each coordinate the cell centre, or the face of the ball inside the cell), and the cells which
meet the ball are joined (`cell_ball_reach`).
* `cell_ball_site`. -/

open scoped Classical

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity ParamWalks

variable {S : SeqDom}

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)

/-- **A cell which meets a ball with faces on the fine lattice contains a site of the ball.** -/
lemma cell_ball_site {a ρ : ℝ} (ha : 0 < a) {K : ℕ} (hp : ellT S.L S.mT = K * a)
    (hae : ∃ A : ℤ, a = A * eta S.L S.k) {yt : Fin 4 → ℝ} (hρ : 0 ≤ ρ)
    (hlo : ∀ ν, ∃ k : ℤ, yt ν - ρ = k * eta S.L S.k) (hhi : ∀ ν, ∃ k : ℤ, yt ν + ρ = k * eta S.L S.k)
    {c : Torus} (hc : c ∈ ballCells (ellT S.L S.mT) a (projT (ellT S.L S.mT) yt) ρ) :
    ∃ x : Fine, S.ef x ∈ cell a c ∧ dist (S.ef x) (projT (ellT S.L S.mT) yt) ≤ ρ := by
  have hdist : dist c (projT (ellT S.L S.mT) yt) ≤ ρ + a / 2 := by
    obtain ⟨_, x, hx1, hx2⟩ := hc
    calc dist c (projT (ellT S.L S.mT) yt) ≤ dist c x + dist x (projT (ellT S.L S.mT) yt) := dist_triangle _ _ _
      _ ≤ a / 2 + ρ := add_le_add (by rw [dist_comm]; exact hx1) hx2
      _ = ρ + a / 2 := by ring
  obtain ⟨Kv, rfl, hKv⟩ := lat_int_of_dist hp hc.1 hdist
  obtain ⟨A, hA⟩ := hae
  -- the coordinates of the site
  have hw : ∀ ν, ∃ w : ℝ, (∃ k : ℤ, w = k * eta S.L S.k) ∧ |w - (Kv ν : ℝ) * a| ≤ a / 2 ∧ |w - yt ν| ≤ ρ := by
    intro ν
    have h := hKv ν
    rw [abs_le] at h
    by_cases h1 : |(Kv ν : ℝ) * a - yt ν| ≤ ρ
    · refine ⟨(Kv ν : ℝ) * a, ⟨Kv ν * A, by rw [hA]; push_cast; ring⟩, by simp; linarith, ?_⟩
      exact h1
    · rw [abs_le, not_and_or, not_le, not_le] at h1
      rcases h1 with h1 | h1
      · obtain ⟨k, hk⟩ := hlo ν
        refine ⟨yt ν - ρ, ⟨k, hk⟩, ?_, ?_⟩
        · rw [abs_le]; constructor <;> linarith
        · rw [abs_le]; constructor <;> linarith
      · obtain ⟨k, hk⟩ := hhi ν
        refine ⟨yt ν + ρ, ⟨k, hk⟩, ?_, ?_⟩
        · rw [abs_le]; constructor <;> linarith
        · rw [abs_le]; constructor <;> linarith
  choose w hwL hwc hwy using hw
  choose kw hkw using hwL
  -- the site
  have hmem : projT (ellT S.L S.mT) w ∈ S.TL 0 := by
    intro ν
    refine ⟨kw ν, ?_⟩
    show (((w ν : ℝ)) : AddCircle (ellT S.L S.mT)) = _
    rw [hkw ν]
    simp [sp, eta]
  rw [SeqDom.TL, ← range_emb (N := SequenceAverages.N0 S) S.Lpos (SequenceAverages.N0_eq S)] at hmem
  obtain ⟨x, hx⟩ := hmem
  refine ⟨x, ?_, ?_⟩
  · rw [mem_cell, ← dist_eq_norm]
    have hx' : S.ef x = projT (ellT S.L S.mT) w := hx
    rw [hx']
    exact (dist_projT_le w _).trans (norm_le_of_coord' (by linarith) fun ν => by
      simpa only [Pi.sub_apply] using hwc ν)
  · have hx' : S.ef x = projT (ellT S.L S.mT) w := hx
    rw [hx']
    exact (dist_projT_le w yt).trans (norm_le_of_coord' hρ fun ν => by
      simpa only [Pi.sub_apply] using hwy ν)

variable {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}

/-- The lift of the centre of a cube. -/
def cubeLift (q : Cube S hM hR) : Fin 4 → ℝ := fun ν => ((cubeCI hM hR q ν : ℝ) + 1 / 2) * eta S.L S.k

/-- The radius of the ball of the sites of `□̃^r`. -/
def enlRadius (q : Cube S hM hR) (r : ℕ) : ℝ :=
  (((r + 1 : ℕ) : ℝ) * ((S.L ^ (S.mM + (q.1 : ℕ)) : ℕ) : ℝ) - 1 / 2) * eta S.L S.k

lemma projT_cubeLift (q : Cube S hM hR) : projT (ellT S.L S.mT) (cubeLift q) = cubeC hM hR (q := q) :=
  funext fun ν => (cubeC_eq hM hR q ν).symm

lemma enlRadius_nonneg (q : Cube S hM hR) (r : ℕ) : 0 ≤ enlRadius q r := by
  have heta := eta_pos (k := S.k) S.Lpos
  have h1 : (1 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) * ((S.L ^ (S.mM + (q.1 : ℕ)) : ℕ) : ℝ) := by
    have h2 : (1 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le r)
    have h3 : (1 : ℝ) ≤ ((S.L ^ (S.mM + (q.1 : ℕ)) : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow _ _ S.Lpos
    nlinarith
  unfold enlRadius
  exact mul_nonneg (by linarith) heta.le

/-- **The sites of `□̃^r` are those in the closed ball of radius `(r + 1)s_M - a₀/2` about its centre.** -/
lemma mem_enl_iff_ball (q : Cube S hM hR) (r : ℕ) (x : Fine) :
    x ∈ enl q r ↔ dist (S.ef x) (projT (ellT S.L S.mT) (cubeLift q)) ≤ enlRadius q r := by
  have heta := eta_pos (k := S.k) S.Lpos
  rw [projT_cubeLift]
  show dist (S.ef x) (cubeC hM hR (q := q)) ≤ ((r : ℝ) + 1) * sM S q.1 ↔ _
  set A : ℤ := ((r + 1 : ℕ) : ℤ) * ((S.L ^ (S.mM + (q.1 : ℕ)) : ℕ) : ℤ)
  have hsM : ((r : ℝ) + 1) * sM S q.1 = (A : ℝ) * eta S.L S.k := by
    simp only [sM, sp, A]; push_cast; ring
  have hρ : enlRadius q r = ((A : ℝ) - 1 / 2) * eta S.L S.k := by simp only [enlRadius, A]; push_cast; ring
  have hA0 : (0 : ℝ) ≤ (A : ℝ) * eta S.L S.k := by rw [← hsM]; have := sM_pos (S := S) q.1; positivity
  have hρ0 : (0 : ℝ) ≤ ((A : ℝ) - 1 / 2) * eta S.L S.k := hρ ▸ enlRadius_nonneg q r
  rw [hsM, hρ, dist_eq_norm, pi_norm_le_iff_of_nonneg hA0, pi_norm_le_iff_of_nonneg hρ0]
  refine forall_congr' fun ν => ?_
  rw [Pi.sub_apply, cubeC_eq hM hR q ν, norm_site_sub_half S x _ ν, mul_le_mul_iff_of_pos_right heta,
    mul_le_mul_iff_of_pos_right heta]
  set d := (x ν - (cubeCI hM hR q ν : ZMod (SequenceAverages.N0 S))).valMinAbs
  constructor
  · intro h
    rw [abs_le] at h ⊢
    obtain ⟨h1, h2⟩ := h
    have h1' : -A + 1 ≤ d := by
      have : ((-A + 1 : ℤ) : ℝ) - 1 < d := by push_cast; linarith
      exact_mod_cast (Int.cast_lt.mp (by push_cast at this ⊢; linarith : ((-A : ℤ) : ℝ) < d))
    have h2' : d ≤ A := by
      have : (d : ℝ) < A + 1 := by linarith
      exact_mod_cast (Int.lt_add_one_iff.mp (by exact_mod_cast this))
    have h1r : ((-A + 1 : ℤ) : ℝ) ≤ d := by exact_mod_cast h1'
    have h2r : (d : ℝ) ≤ A := by exact_mod_cast h2'
    push_cast at h1r
    constructor <;> linarith
  · intro h
    rw [abs_le] at h ⊢
    constructor <;> linarith [h.1, h.2]

lemma cubeLift_faces (q : Cube S hM hR) (r : ℕ) (ν : Fin 4) :
    (∃ k : ℤ, cubeLift q ν - enlRadius q r = k * eta S.L S.k) ∧
      ∃ k : ℤ, cubeLift q ν + enlRadius q r = k * eta S.L S.k := by
  set A : ℤ := ((r + 1 : ℕ) : ℤ) * ((S.L ^ (S.mM + (q.1 : ℕ)) : ℕ) : ℤ)
  have hρ : enlRadius q r = ((A : ℝ) - 1 / 2) * eta S.L S.k := by simp only [enlRadius, A]; push_cast; ring
  refine ⟨⟨cubeCI hM hR q ν - A + 1, ?_⟩, ⟨cubeCI hM hR q ν + A, ?_⟩⟩ <;>
    · rw [hρ]; simp only [cubeLift]; push_cast; ring

/-- The cells of the grid of side `a` which contain a site of `□̃^r`. -/
def enlCells (a : ℝ) (q : Cube S hM hR) (r : ℕ) : Set Torus :=
  {c | c ∈ Lat (ellT S.L S.mT) a ∧ ∃ x ∈ enl q r, S.ef x ∈ cell a c}

/-- **The cells which contain a site of `□̃^r` are joined by steps `± a` through such cells.** -/
theorem enl_cells_reach {m n : ℕ} (hmn : m + n ≤ S.mT + S.k) (q : Cube S hM hR) (r : ℕ) {c c' : Torus}
    (hc : c ∈ enlCells (piSide (S := S) m n) q r) (hc' : c' ∈ enlCells (piSide (S := S) m n) q r) :
    Relation.ReflTransGen (StepIn (ellT S.L S.mT) (piSide (S := S) m n) (enlCells (piSide (S := S) m n) q r)) c c' := by
  set a := piSide (S := S) m n
  have ha : 0 < a := piSide_pos m n
  have hp := RetainedSmallField.ellT_eq_gridSide S hmn
  have hae : ∃ A : ℤ, a = A * eta S.L S.k := ⟨(S.L ^ (m + n) : ℕ), by show piSide (S := S) m n = _; rw [piSide_eq]; push_cast; ring⟩
  have hball : ∀ {d : Torus}, d ∈ enlCells a q r → d ∈ ballCells (ellT S.L S.mT) a (projT (ellT S.L S.mT) (cubeLift q))
      (enlRadius q r) := by
    rintro d ⟨hd, x, hx, hxd⟩
    exact ⟨hd, S.ef x, hxd, (mem_enl_iff_ball q r x).1 hx⟩
  have hsub : ballCells (ellT S.L S.mT) a (projT (ellT S.L S.mT) (cubeLift q)) (enlRadius q r) ⊆ enlCells a q r := by
    intro d hd
    obtain ⟨x, hx1, hx2⟩ := cell_ball_site ha hp hae (enlRadius_nonneg q r) (fun ν => (cubeLift_faces q r ν).1)
      (fun ν => (cubeLift_faces q r ν).2) hd
    exact ⟨hd.1, x, (mem_enl_iff_ball q r x).2 hx2, hx1⟩
  exact reach_mono hsub (cell_ball_reach ha hp (enlRadius_nonneg q r) (hball hc) (hball hc'))

end WalkFamilies
end CoreLean
