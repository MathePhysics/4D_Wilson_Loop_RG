module

public import CoreLean.TermGeometry2

@[expose] public section

/-! # `lem:term-geometry`(iv)

BALABAN_CORE.tex (`959793639893`), `lem:term-geometry`(iv) with its proof.

* `lat_near`: a point of the lattice of spacing `a` is within less than `s/2` of a point of the lattice of spacing
  `s = oa`, `o` odd (balanced division of the coordinates);
* `corner_parity`: the centres `c` of the cubes of `π_m` differ from the corner `y_□` of a cube at scale `m` by
  `s(ℤ + ½)` in every coordinate, so that `‖c − y_□‖ < (t + 3/2)s` gives `‖c − y_□‖ ⩽ (t + ½)s`;
* `box_nonempty`: the box of a term treated by its box is not empty (the point `z`, respectively `ef z`, of the term
  lies on the lattice of spacing `a_j`, and `Ma_{λ−1}/a_j = L^{m_M+λ−1−j}` is odd);
* `box_sub_cube4`: if a point of `Z_τ` is within `⅔Ma_{λ−1}` of the centre of a cube at scale `λ − 1`, then
  `Z_τ ⊂ □^{∼4}` (the points of `Z_τ` are within `(4 + ½ + ⅔)Ma_{λ−1}` of the centre, and the parity);
* `term_geometry_iv`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex StepCubes RetainedVariational

variable {S : SeqDom}

/-- **The nearest point of a coarser lattice of odd ratio.** -/
lemma lat_near {a : ℝ} (ha : 0 < a) {o : ℕ} (ho : Odd o) {p : Tor (ellT S.L S.mT)}
    (hp : p ∈ Lat (ellT S.L S.mT) a) :
    ∃ c ∈ Lat (ellT S.L S.mT) (o * a), ‖p - c‖ < o * a / 2 := by
  obtain ⟨t, rfl⟩ := ho
  have hs : (0 : ℝ) < ((2 * t + 1 : ℕ) : ℝ) * a := by positivity
  -- the balanced division of each coordinate
  have hdiv : ∀ r : ℤ, ∃ b e : ℤ, r = (2 * t + 1 : ℤ) * b + e ∧ 2 * |e| < 2 * t + 1 := fun r => by
    by_cases h : 2 * (r % (2 * t + 1)) < 2 * t + 1
    · refine ⟨r / (2 * t + 1), r % (2 * t + 1), by have := Int.mul_ediv_add_emod r (2 * t + 1); linarith, ?_⟩
      rw [abs_of_nonneg (Int.emod_nonneg r (by omega))]; exact h
    · refine ⟨r / (2 * t + 1) + 1, r % (2 * t + 1) - (2 * t + 1), ?_, ?_⟩
      · have := Int.mul_ediv_add_emod r (2 * t + 1); linarith
      · have h1 := Int.emod_lt_of_pos r (show (0 : ℤ) < 2 * t + 1 by omega)
        rw [abs_of_neg (by omega)]; omega
  choose r hr using hp
  choose b e hbe using fun ν => hdiv (r ν)
  refine ⟨fun ν => (((b ν : ℝ) * (((2 * t + 1 : ℕ) : ℝ) * a) : ℝ) : AddCircle (ellT S.L S.mT)),
    fun ν => ⟨b ν, rfl⟩, (pi_norm_lt_iff (by positivity)).2 fun ν => ?_⟩
  rw [Pi.sub_apply, hr ν, ← AddCircle.coe_sub]
  have e1 : (r ν : ℝ) * a - (b ν : ℝ) * (((2 * t + 1 : ℕ) : ℝ) * a) = (e ν : ℝ) * a := by
    rw [(hbe ν).1]; push_cast; ring
  rw [e1]
  refine (norm_coe_le _).trans_lt ?_
  have h2 := (hbe ν).2
  have h3 : (2 * |(e ν : ℝ)| : ℝ) < 2 * t + 1 := by exact_mod_cast h2
  rw [abs_mul, abs_of_pos ha]
  push_cast
  nlinarith

/-- **The parity of the centres relative to the corner.** -/
lemma corner_parity {m : ℕ} (hm : m ≤ S.k) (k : Fin 4 → Fin (stepQ S m)) {c : Tor (ellT S.L S.mT)}
    (hc : c ∈ Lat (ellT S.L S.mT) (stepSide S m)) (t : ℕ)
    (h : ‖c - cornerPt S m k‖ < (t + 3 / 2) * stepSide S m) :
    ‖c - cornerPt S m k‖ ≤ (t + 1 / 2) * stepSide S m := by
  have hs := stepSide_pos S m
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun ν => ?_
  have hν : ‖(c - cornerPt S m k) ν‖ < (t + 3 / 2) * stepSide S m := (norm_le_pi_norm _ ν).trans_lt h
  obtain ⟨b, hb⟩ := hc ν
  -- the coordinate difference is `s(b − k − ½)`
  have e : (c - cornerPt S m k) ν =
      (((stepSide S m * ((b : ℝ) - ((k ν : ℕ) : ℝ) - 1 / 2)) : ℝ) : AddCircle (ellT S.L S.mT)) := by
    rw [Pi.sub_apply, hb]
    show (((b : ℝ) * stepSide S m : ℝ) : AddCircle (ellT S.L S.mT)) -
      ((stepSide S m * (((k ν : ℕ) : ℝ) + 1 / 2) : ℝ) : AddCircle (ellT S.L S.mT)) = _
    rw [← AddCircle.coe_sub]; congr 1; ring
  rw [e] at hν ⊢
  obtain ⟨n₀, hn₀⟩ := rep_coe (ellT S.L S.mT) (stepSide S m * ((b : ℝ) - ((k ν : ℕ) : ℝ) - 1 / 2))
  rw [norm_eq_abs_rep, hn₀] at hν ⊢
  -- with `p = qs` the value is `s|i + ½|` for an integer `i`
  have hp := ellT_eq_stepQ S hm
  set i : ℤ := b - ((k ν : ℕ) : ℤ) - n₀ * (stepQ S m : ℤ) - 1 with hi
  have ei : stepSide S m * ((b : ℝ) - ((k ν : ℕ) : ℝ) - 1 / 2) - (n₀ : ℝ) * ellT S.L S.mT =
      stepSide S m * ((i : ℝ) + 1 / 2) := by
    rw [hp, hi]; push_cast; ring
  rw [ei, abs_mul, abs_of_pos hs] at hν ⊢
  have h1 : |(i : ℝ) + 1 / 2| < t + 3 / 2 := by
    by_contra hge; push Not at hge; nlinarith
  rw [abs_lt] at h1
  have hi1 : -(t : ℤ) - 1 ≤ i := by
    have : (-(t : ℝ) - 2) < i := by linarith
    have : -(t : ℤ) - 2 < i := by exact_mod_cast this
    omega
  have hi2 : i ≤ t := by
    have : (i : ℝ) < t + 1 := by linarith
    have : i < (t : ℤ) + 1 := by exact_mod_cast this
    omega
  have hi1' : (-(t : ℝ) - 1) ≤ i := by exact_mod_cast hi1
  have hi2' : (i : ℝ) ≤ t := by exact_mod_cast hi2
  have : |(i : ℝ) + 1 / 2| ≤ t + 1 / 2 := by rw [abs_le]; constructor <;> linarith
  nlinarith

/-- **The box of a term treated by its box is not empty.** -/
lemma box_nonempty {n : ℕ} (D : OldTermData S n) {τ : OldTerm S} (hτ : τ.Mem D) (hbox : TreatedByBox S D τ) :
    (box S n τ).Nonempty := by
  obtain ⟨hj1, -⟩ := OldTerm.scale_mem hτ
  set lv := level S n τ.set with hlv
  have hlvj : τ.scale + 1 ≤ lv := by have := hbox.1; omega
  -- a point of the set on the lattice of spacing `a_j`
  obtain ⟨p, hpX, hpL⟩ : ∃ p ∈ τ.set, p ∈ S.TL τ.scale := by
    rcases τ with ⟨j, X, z⟩ | ⟨j, z⟩
    · exact ⟨z, hτ.2.2.2.2.1, (D.Zs_sub j hτ.2.2.1).1⟩
    · refine ⟨S.ef z, ?_, S.ef_mem_TL_of hτ.2.2.1⟩
      show S.ef z ∈ cell (2 * sp S.L S.k j) (S.ef z)
      rw [mem_cell, sub_self, norm_zero]; have := Lattices.sp_pos (k := S.k) S.Lpos j; positivity
  have ho : Odd (S.L ^ (S.mM + (lv - 1 - τ.scale))) := S.L_odd.pow
  have hspj := Lattices.sp_pos (k := S.k) S.Lpos τ.scale
  obtain ⟨c, hc, hpc⟩ := lat_near hspj ho hpL
  have es : ((S.L ^ (S.mM + (lv - 1 - τ.scale)) : ℕ) : ℝ) * sp S.L S.k τ.scale = stepSide S (lv - 1) := by
    have := stepSide_add (S := S) τ.scale (lv - 1 - τ.scale)
    rw [show τ.scale + (lv - 1 - τ.scale) = lv - 1 by omega] at this
    rw [this]; unfold stepSide; push_cast; rw [pow_add]; ring
  rw [es] at hc hpc
  refine ⟨p, c, hc, hpc.le, c, hc, by rw [sub_self, norm_zero]; exact (stepSide_pos S _).le, p, hpX, hpc⟩

/-- **A box near the centre of a cube at the scale `λ − 1` lies in its `∼4`.** -/
lemma box_sub_cube4 {n : ℕ} (D : OldTermData S n) {τ : OldTerm S} (hbox : TreatedByBox S D τ)
    {m : ℕ} (hm : m ≤ S.k) (hmlv : m = level S n τ.set - 1) (k : Fin 4 → Fin (stepQ S m))
    {x₀ : Tor (ellT S.L S.mT)} (hx₀ : x₀ ∈ box S n τ) (hnear : ‖x₀ - cornerPt S m k‖ < 2 / 3 * stepSide S m) :
    box S n τ ⊆ tildeIter S (gridSide S (S.L ^ S.mM) m) 4 (stepCube S m k) := by
  have hs := stepSide_pos S m
  subst hmlv
  obtain ⟨x₁, hx₁, h01⟩ := Zl_near hx₀
  intro z hz
  obtain ⟨c, hcL, hzc, c', -, hcc', x, hx, hxc'⟩ := hz
  have hdiam := hbox.2 x hx x₁ hx₁
  -- `‖c − y_□‖ < (4 + 3/2)s`
  have hcy : ‖c - cornerPt S (level S n τ.set - 1) k‖ < (4 + 3 / 2) * stepSide S (level S n τ.set - 1) := by
    have e : c - cornerPt S (level S n τ.set - 1) k =
        (c - c') + (c' - x) + (x - x₁) - (x₀ - x₁) + (x₀ - cornerPt S (level S n τ.set - 1) k) := by abel
    rw [e]
    have t1 := norm_add_le ((c - c') + (c' - x) + (x - x₁) - (x₀ - x₁)) (x₀ - cornerPt S (level S n τ.set - 1) k)
    have t2 := norm_sub_le ((c - c') + (c' - x) + (x - x₁)) (x₀ - x₁)
    have t3 := norm_add_le ((c - c') + (c' - x)) (x - x₁)
    have t4 := norm_add_le (c - c') (c' - x)
    have t5 : ‖c' - x‖ = ‖x - c'‖ := norm_sub_rev _ _
    linarith
  have hc := corner_parity hm k hcL 4 (by push_cast; linarith)
  rw [mem_tilde_iff hm k 4]
  have e : z - cornerPt S (level S n τ.set - 1) k = (z - c) + (c - cornerPt S (level S n τ.set - 1) k) := by abel
  rw [e]
  have := norm_add_le (z - c) (c - cornerPt S (level S n τ.set - 1) k)
  push_cast
  linarith

/-- **`lem:term-geometry`(iv)** (see the module documentation), with `L ⩾ 15` (in the core `L ⩾ 28` from
`def:block-size` on). -/
theorem term_geometry_iv {n : ℕ} (hn : n + 1 ≤ S.k) (hR : 27 ≤ S.R) (hΩ : S.Ω (n + 2) = ∅) (hL : 15 ≤ S.L)
    (D : OldTermData S n) {τ : OldTerm S} (hτ : τ.Mem D) (hbox : TreatedByBox S D τ) :
    (∃ k' : Fin 4 → Fin (stepQ S (level S n τ.set - 1)), IsGood S (level S n τ.set - 1) k' ∧
      box S n τ ⊆ tildeIter S (gridSide S (S.L ^ S.mM) (level S n τ.set - 1)) 4
        (stepCube S (level S n τ.set - 1) k')) ∧
    ∀ (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (stepQ S m) // IsGood S m k}),
      (∃ x ∈ box S n τ, seqZeta S n (some ⟨m, k⟩) x ≠ 0) →
      (level S n τ.set = m ∨ level S n τ.set = (m : ℕ) + 1) ∧
      box S n τ ⊆ tildeIter S (gridSide S (S.L ^ S.mM) m) 4 (stepCube S m k.1) ∧
      (τ.set ⊆ tildeIter S (gridSide S (S.L ^ S.mM) m) 2 (stepCube S m k.1) →
        box S n τ ⊆ tildeIter S (gridSide S (S.L ^ S.mM) m) 3 (stepCube S m k.1)) ∧
      (¬ τ.set ⊆ tildeIter S (gridSide S (S.L ^ S.mM) m) 2 (stepCube S m k.1) →
        ∀ p ∈ τ.set, ∀ w, seqZeta S n (some ⟨m, k⟩) w ≠ 0 → stepSide S m ≤ ‖p - w‖) := by
  classical
  obtain ⟨hj1, -⟩ := OldTerm.scale_mem hτ
  obtain ⟨hlev, hspec⟩ := level_spec (S := S) n τ.set
  set lv := level S n τ.set with hlv
  have hlv2 : 2 ≤ lv := by have := hbox.1; omega
  have hlvk : lv - 1 ≤ S.k := by omega
  refine ⟨?_, fun m k ⟨x₀, hx₀, hz₀⟩ => ?_⟩
  · -- the cube of `𝒢_λ` at a point of the box
    obtain ⟨x₀, hx₀⟩ := box_nonempty D hτ hbox
    have hb0 := hspec (by omega) x₀ hx₀
    rw [badFn_eq] at hb0
    obtain ⟨k', hk', hz'⟩ : ∃ k' ∈ Finset.univ.filter (IsGood S (lv - 1)), scaleZeta S (lv - 1) k' x₀ ≠ 0 := by
      by_contra hcon
      push Not at hcon
      rw [Finset.sum_eq_zero hcon] at hb0
      norm_num at hb0
    exact ⟨k', (Finset.mem_filter.1 hk').2,
      box_sub_cube4 D hbox hlvk rfl k' hx₀ (scaleZeta_near (lv - 1) k' hz')⟩
  have hm : (m : ℕ) ≤ S.k := by omega
  have hs := stepSide_pos S m
  obtain ⟨hnear, hfar, -, -⟩ := scale_partition_iii hn hR hΩ m k hz₀
  obtain ⟨x₁, hx₁, h01⟩ := Zl_near hx₀
  -- `λ ⩽ m + 1`: the factor `b_λ` of `ζ_□`
  have hlvm1 : lv ≤ (m : ℕ) + 1 := by
    by_contra hgt; push Not at hgt
    apply hz₀
    show scaleZeta S m k.1 x₀ * ∏ m' ∈ Finset.Ioc (m : ℕ) n, badFn S m' x₀ = 0
    rw [Finset.prod_eq_zero (i := lv - 1) (Finset.mem_Ioc.2 ⟨by omega, by omega⟩) (hspec (by omega) x₀ hx₀),
      mul_zero]
  -- `λ ⩾ m`: otherwise `b_m` vanishes on `Z^{(m)}_X`
  have hlvm : (m : ℕ) ≤ lv := by
    by_contra hlt; push Not at hlt
    have hm3 : 3 ≤ (m : ℕ) := by omega
    have hx0Ω : x₀ ∈ S.Ω ((m : ℕ)) := by
      by_contra hnot
      have := hfar x₀ (fun h => hnot (S.Ω_succ _ h))
      rw [sub_self, norm_zero] at this; linarith
    have hx0Ω1 : x₀ ∈ S.Ω ((m : ℕ) + 1) := by
      by_contra hnot
      have := hfar x₀ hnot
      rw [sub_self, norm_zero] at this; linarith
    have hle : (m : ℕ) ≤ lv := by
      refine le_level (by omega) (by omega) fun y' hy' => ?_
      refine scale_partition_ii_zero (by omega) fun w hw => ?_
      have hw' : w ∉ S.Ω (m : ℕ) := by rw [show (m : ℕ) - 1 + 1 = (m : ℕ) by omega] at hw; exact hw
      have hsep := sep_point (S := S) (j := (m : ℕ)) (by omega) (by omega) hx0Ω1 hw'
      obtain ⟨x, hx, hyx⟩ := Zl_near hy'
      have hdiam := hbox.2 x hx x₁ hx₁
      have hs1 : stepSide S (lv - 1) ≤ stepSide S ((m : ℕ) - 1) := by
        have := stepSide_add (S := S) (lv - 1) ((m : ℕ) - 1 - (lv - 1))
        rw [show lv - 1 + ((m : ℕ) - 1 - (lv - 1)) = (m : ℕ) - 1 by omega] at this
        rw [this]
        have hL1 : (1 : ℝ) ≤ (S.L : ℝ) ^ ((m : ℕ) - 1 - (lv - 1)) := one_le_pow₀ (by exact_mod_cast S.Lpos)
        have := stepSide_pos S (lv - 1)
        nlinarith
      have e1 : ((S.R * S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k (m : ℕ) = S.R * (S.L * stepSide S ((m : ℕ) - 1)) := by
        have := stepSide_add (S := S) ((m : ℕ) - 1) 1
        rw [show (m : ℕ) - 1 + 1 = (m : ℕ) by omega] at this
        have e : ((S.R * S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k (m : ℕ) = S.R * stepSide S (m : ℕ) := by
          unfold stepSide; push_cast; ring
        rw [e, this]; ring
      rw [e1] at hsep
      have htri : ‖x₀ - w‖ ≤ ‖y' - w‖ + ‖y' - x‖ + ‖x - x₁‖ + ‖x₀ - x₁‖ := by
        have e : x₀ - w = (y' - w) - (y' - x) - (x - x₁) + (x₀ - x₁) := by abel
        rw [e]
        have t1 := norm_add_le ((y' - w) - (y' - x) - (x - x₁)) (x₀ - x₁)
        have t2 := norm_sub_le ((y' - w) - (y' - x)) (x - x₁)
        have t3 := norm_sub_le (y' - w) (y' - x)
        linarith
      rw [show (m : ℕ) - 1 = (m : ℕ) - 1 by rfl] at hyx
      have hL3 : (3 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L
      have hR27 : (27 : ℝ) ≤ S.R := by exact_mod_cast hR
      have hs0 := stepSide_pos S ((m : ℕ) - 1)
      nlinarith [mul_le_mul_of_nonneg_right hR27 (show (0 : ℝ) ≤ S.L * stepSide S ((m : ℕ) - 1) by positivity)]
    omega
  -- the case `λ = m`: the box lies in `□`
  have hcase_m : lv = m → ∀ z ∈ box S n τ, ‖z - cornerPt S m k.1‖ ≤ stepSide S m := by
    intro hlve z hz
    obtain ⟨c, -, hzc, c', -, hcc', x, hx, hxc'⟩ := hz
    have hdiam := hbox.2 x hx x₁ hx₁
    rw [← hlv] at hzc hcc' hxc' h01 hdiam
    have es : stepSide S (lv - 1) * S.L = stepSide S m := by
      have := stepSide_add (S := S) (lv - 1) 1
      rw [show lv - 1 + 1 = (m : ℕ) by omega] at this; rw [this]; ring
    have hL15 : (15 : ℝ) ≤ S.L := by exact_mod_cast hL
    have hs' := stepSide_pos S (lv - 1)
    have e : z - cornerPt S m k.1 = (z - c) + (c - c') + (c' - x) + (x - x₁) - (x₀ - x₁) + (x₀ - cornerPt S m k.1) := by
      abel
    rw [e]
    have t1 := norm_add_le ((z - c) + (c - c') + (c' - x) + (x - x₁) - (x₀ - x₁)) (x₀ - cornerPt S m k.1)
    have t2 := norm_sub_le ((z - c) + (c - c') + (c' - x) + (x - x₁)) (x₀ - x₁)
    have t3 := norm_add_le ((z - c) + (c - c') + (c' - x)) (x - x₁)
    have t4 := norm_add_le ((z - c) + (c - c')) (c' - x)
    have t5 := norm_add_le (z - c) (c - c')
    have t6 : ‖c' - x‖ = ‖x - c'‖ := norm_sub_rev _ _
    nlinarith
  refine ⟨by omega, ?_, ?_, ?_⟩
  · -- `Z_τ ⊂ □^{∼4}`
    rcases (show lv = m ∨ lv = (m : ℕ) + 1 by omega) with he | he
    · intro z hz
      rw [mem_tilde_iff hm k.1 4]; push_cast
      linarith [hcase_m he z hz]
    · exact box_sub_cube4 D hbox hm (by omega) k.1 hx₀ hnear
  · -- `X_τ ⊂ □^{∼2}` gives `Z_τ ⊂ □^{∼3}`
    intro hX2 z hz
    rcases (show lv = m ∨ lv = (m : ℕ) + 1 by omega) with he | he
    · rw [mem_tilde_iff hm k.1 3]; push_cast
      linarith [hcase_m he z hz]
    · obtain ⟨c, hcL, hzc, c', hc'L, hcc', x, hx, hxc'⟩ := hz
      rw [← hlv, show lv - 1 = (m : ℕ) by omega] at hzc hcc' hxc' hcL hc'L
      have hx3 := (mem_tilde_iff hm k.1 2).1 (hX2 hx)
      push_cast at hx3
      have hc'y : ‖c' - cornerPt S m k.1‖ < (2 + 3 / 2) * stepSide S m := by
        have e : c' - cornerPt S m k.1 = -(x - c') + (x - cornerPt S m k.1) := by abel
        rw [e]
        have := norm_add_le (-(x - c')) (x - cornerPt S m k.1)
        rw [norm_neg] at this; linarith
      have hc' := corner_parity hm k.1 hc'L 2 (by push_cast; linarith)
      rw [mem_tilde_iff hm k.1 3]
      have e : z - cornerPt S m k.1 = (z - c) + (c - c') + (c' - cornerPt S m k.1) := by abel
      rw [e]
      have t1 := norm_add_le ((z - c) + (c - c')) (c' - cornerPt S m k.1)
      have t2 := norm_add_le (z - c) (c - c')
      push_cast at hc' ⊢
      linarith
  · -- `X_τ ⊄ □^{∼2}`: the distance from the support of `ζ_□`
    intro hX2 p hp w hw
    obtain ⟨-, -, -, -⟩ := scale_partition_iii hn hR hΩ m k hw
    have hwy := (scale_partition_iii hn hR hΩ m k hw).1
    have hsub : ∃ p₀ ∈ τ.set, 3 * stepSide S m < ‖p₀ - cornerPt S m k.1‖ := by
      by_contra hcon; push Not at hcon
      exact hX2 fun q hq => (mem_tilde_iff hm k.1 2).2 (by push_cast; linarith [hcon q hq])
    obtain ⟨p₀, hp₀, hp₀y⟩ := hsub
    have hdiam := hbox.2 p hp p₀ hp₀
    have hs1 : stepSide S (lv - 1) ≤ stepSide S m := by
      have := stepSide_add (S := S) (lv - 1) ((m : ℕ) - (lv - 1))
      rw [show lv - 1 + ((m : ℕ) - (lv - 1)) = (m : ℕ) by omega] at this
      rw [this]
      have hL1 : (1 : ℝ) ≤ (S.L : ℝ) ^ ((m : ℕ) - (lv - 1)) := one_le_pow₀ (by exact_mod_cast S.Lpos)
      have := stepSide_pos S (lv - 1)
      nlinarith
    have e : p₀ - cornerPt S m k.1 = -(p - p₀) + (p - w) + (w - cornerPt S m k.1) := by abel
    have t := norm_add_le (-(p - p₀) + (p - w)) (w - cornerPt S m k.1)
    have t2 := norm_add_le (-(p - p₀)) (p - w)
    rw [norm_neg] at t2
    rw [e] at hp₀y
    linarith

end RetainedSmallField
end CoreLean

end
