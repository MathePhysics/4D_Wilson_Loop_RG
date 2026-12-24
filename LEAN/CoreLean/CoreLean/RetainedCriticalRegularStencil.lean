module

public import CoreLean.RetainedCriticalRegularDomain
public import CoreLean.RetainedCriticalRegularLocalEstimate

@[expose] public section

/-! Observation plaquette and its value and difference stencils. -/

namespace CoreLean.RetainedVariational

open Lattices LatticePaths SeqDom SequenceAverages RetainedGauge WalkLocal Blocks SmallFieldBlocks

noncomputable section

local notation "Torus[" S "]" => Tor (ellT (SeqDom.L S) (SeqDom.mT S))
local notation "Fine[" S "]" => Site (SequenceAverages.N0 S)

private def observationRealPoint (S : SeqDom) (x : CoverSite) : Fin 4 → ℝ :=
  fun i => (x i : ℝ) * a0 S

private theorem observation_realPoint_proj (S : SeqDom) (x : CoverSite) :
    projT (ellT S.L S.mT) (observationRealPoint S x) =
      S.ef (reduceCover (SequenceAverages.N0 S) x) := by
  funext i
  let u := reduceCover (SequenceAverages.N0 S) x i
  change (((x i : ℝ) * eta S.L S.k : ℝ) : AddCircle (ellT S.L S.mT)) =
    (((u.val : ℝ) * eta S.L S.k : ℝ) : AddCircle (ellT S.L S.mT))
  rw [← sub_eq_zero, ← AddCircle.coe_sub, ← sub_mul,
    ← Int.cast_natCast u.val, ← Int.cast_sub,
    coe_mul_eq_zero_iff (eta_pos S.Lpos) (ellT_eq_N S.Lpos (N0_eq S)),
    ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  rw [Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val]
  change u - u = 0
  exact sub_self _

private theorem observation_segment_in_ball {period r : ℝ} (hr : 0 ≤ r)
    (p v : Fin 4 → ℝ) (hV : ∀ i, |v i| ≤ r) (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    projT period (p + s • v) ∈ Metric.closedBall (projT period (p + v)) r := by
  apply Metric.mem_closedBall.mpr
  apply (dist_pi_le_iff hr).2
  intro i
  change dist (((p + s • v) i : ℝ) : AddCircle period) (((p + v) i : ℝ) : AddCircle period) ≤ r
  rw [dist_eq_norm]
  refine (norm_coe_sub_le _ _).trans ?_
  have hComp : (p + s • v) i - (p + v) i = (s - 1) * v i := by
    change p i + s * v i - (p i + v i) = _
    ring
  rw [hComp, abs_mul]
  have hs' : |s - 1| ≤ (1 : ℝ) := abs_le.mpr ⟨by linarith only [hs.1], by linarith only [hs.2]⟩
  exact (mul_le_mul_of_nonneg_right hs' (abs_nonneg _)).trans ((one_mul _).le.trans (hV i))

private theorem observation_real_displacement (T : SeqDom) (t : ℕ) (x z : CoverSite)
    (hNear : ∀ i, |x i - z i| ≤ (2 * T.L ^ t : ℕ)) (i : Fin 4) :
    |(observationRealPoint T z - observationRealPoint T x) i| ≤ 2 * sp T.L T.k t := by
  have hInt := abs_sub_comm (z i) (x i)
  have hCast : |(z i : ℝ) - (x i : ℝ)| ≤ (2 * (T.L : ℝ) ^ t) := by
    exact_mod_cast (hInt ▸ hNear i)
  change |(z i : ℝ) * a0 T - (x i : ℝ) * a0 T| ≤ _
  rw [← sub_mul, abs_mul, abs_of_nonneg (a0_pos T).le]
  exact (mul_le_mul_of_nonneg_right hCast (a0_pos T).le).trans_eq
    (mul_assoc (2 : ℝ) ((T.L : ℝ) ^ t) (a0 T))

private theorem observation_cover_stencil_distance (T : SeqDom) {t : ℕ} (ht : 1 ≤ t)
    (x z : CoverSite) (hNear : ∀ i, |x i - z i| ≤ (2 * T.L ^ t : ℕ))
    (hBall : Metric.closedBall (T.ef (reduceCover (SequenceAverages.N0 T) z)) (2 * sp T.L T.k t) ⊆
      T.Ω (t - 1)) :
    T.dF (bc T.toDomSeq (reduceCover (SequenceAverages.N0 T) x)) (reduceCover (SequenceAverages.N0 T) z) ≤
      12 * T.L := by
  let p := observationRealPoint T x
  let v := observationRealPoint T z - p
  have hEq : p + v = observationRealPoint T z := by dsimp only [v]; abel
  have hEnd : projT (ellT T.L T.mT) (p + v) = T.ef (reduceCover (SequenceAverages.N0 T) z) := by
    rw [hEq]
    exact observation_realPoint_proj T z
  have hV : ∀ i, |v i| ≤ 2 * sp T.L T.k t := observation_real_displacement T t x z hNear
  have hScale : 0 ≤ 2 * sp T.L T.k t := mul_nonneg (by norm_num) (Lattices.sp_pos T.Lpos _).le
  have hSeg (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
      projT (ellT T.L T.mT) (p + s • v) ∈ T.Ω (t - 1) := by
    have hp := observation_segment_in_ball (period := ellT T.L T.mT) hScale p v hV s hs
    rw [hEnd] at hp
    exact hBall hp
  exact critical_regular_observation_stencil_distance T ht _ _ p v
    (observation_realPoint_proj T x) hEnd hV hSeg

/-- The actual fine plaquette lifts to the inner box. Its value and
first-difference stencils have the original layer's spacing and the
bounded observation distance on the auxiliary sequence. -/
theorem critical_regular_observation_plaquette_stencil (S T : SeqDom)
    (hL : S.L = T.L) (hk : S.k = T.k) (z : CoverSite)
    (m t q : ℕ) (ht : 1 ≤ t) (hm : t = m ∨ t = m + 1) (htk : t ≤ T.k) (hq : 3 ≤ q)
    (x : Fine[S]) (i k : Fin 4)
    (hNear : dist (S.ef x) (S.ef (reduceCover (SequenceAverages.N0 S) z)) ≤ sp S.L S.k t)
    (hCorn : PlaqIn (S.ef ⁻¹' S.Ω m) i k x) :
    let width := S.L ^ (S.mM + t)
    let B := criticalRegularObservationBox z width q
    (∀ u ∈ B.fineSites width 0, T.ef (reduceCover (SequenceAverages.N0 T) u) ∈ T.Ω (t - 1) ∧
      (S.ef (reduceCover (SequenceAverages.N0 S) u) ∈ S.Ω t →
        T.ef (reduceCover (SequenceAverages.N0 T) u) ∈ T.Ω t)) →
    (Metric.closedBall (T.ef (reduceCover (SequenceAverages.N0 T) z)) (2 * sp T.L T.k t) ⊆ T.Ω (t - 1)) →
    ∃ p : CoverSite, reduceCover (SequenceAverages.N0 S) p = x ∧
      CoverPlaqIn (B.fineSites width 0) i k p ∧
      ∀ y ∈ ({reduceCover (SequenceAverages.N0 T) p, reduceCover (SequenceAverages.N0 T) p + unit _ i,
        reduceCover (SequenceAverages.N0 T) p + unit _ k} : Set Fine[T]),
        sp S.L S.k m ≤ vectorBlockSpacing T y ∧
        T.dF (bc T.toDomSeq y) (reduceCover (SequenceAverages.N0 T) z) ≤ 12 * T.L := by
  intro width B hDomains hBall
  have hSpacing := a0_pos S
  rw [dist_eq_norm, norm_emb_sub S.Lpos (N0_eq S)] at hNear
  have hNearNat : Blocks.dinf x (reduceCover (SequenceAverages.N0 S) z) ≤ S.L ^ t := by
    apply_mod_cast (le_of_mul_le_mul_right hNear hSpacing :
      (Blocks.dinf x (reduceCover (SequenceAverages.N0 S) z) : ℝ) ≤ (S.L : ℝ) ^ t)
  obtain ⟨p, hp, hLift⟩ := critical_regular_lift_near z x
  have hpBound (a : Fin 4) : |p a - z a| ≤ (S.L ^ t : ℕ) :=
    (hLift a).trans (by exact_mod_cast hNearNat)
  have hStep (d : Fin 4) (v : CoverSite) :
      ∀ a, |(v + coverUnit d) a - z a| ≤ |v a - z a| + 1 := by
    intro a
    rw [show (v + coverUnit d) a - z a = (v a - z a) + coverUnit d a by
      change v a + coverUnit d a - z a = _; abel]
    have hu : |coverUnit d a| ≤ 1 := by
      by_cases h : a = d
      · subst a
        simp [coverUnit]
      · simp [coverUnit, Pi.single_eq_of_ne h]
    exact (abs_add_le _ _).trans (add_le_add_right hu _)
  have hBound (u : CoverSite) (hu : ∀ a, |u a - z a| ≤ (S.L ^ t : ℕ) + 2) :
      u ∈ B.fineSites width 0 ∧ ∀ a, |u a - z a| ≤ (2 * T.L ^ t : ℕ) := by
    have hPow : 2 ≤ S.L ^ t :=
      (by have := S.three_le_L; omega : 2 ≤ S.L).trans (by
        simpa only [pow_one] using Nat.pow_le_pow_right S.Lpos ht)
    have hwidth : S.L ^ t ≤ width := Nat.pow_le_pow_right S.Lpos (Nat.le_add_left _ _)
    have h2 : (2 : ℤ) ≤ ((S.L ^ t : ℕ) : ℤ) := by exact_mod_cast hPow
    have hLe (a : Fin 4) : |u a - z a| ≤ (2 * S.L ^ t : ℕ) := by
      exact (hu a).trans (by rw [Nat.cast_mul, Nat.cast_ofNat]; omega)
    constructor
    · apply (critical_regular_observation_box_bounds z (pow_pos S.Lpos _) 0).1
      intro a
      apply (hLe a).trans
      have hq' : (2 : ℤ) ≤ (q : ℤ) - 1 := by omega
      have hw : (S.L ^ t : ℤ) ≤ (width : ℤ) := by exact_mod_cast hwidth
      exact_mod_cast mul_le_mul hq' hw (Int.natCast_nonneg _) (by omega)
    · simpa only [hL] using hLe
  have h₀ := hBound p (fun a => (hpBound a).trans (by omega))
  have h₁ := hBound (p + coverUnit i) (fun a => (hStep i p a).trans (by linarith only [hpBound a]))
  have h₂ := hBound (p + coverUnit k) (fun a => (hStep k p a).trans (by linarith only [hpBound a]))
  have h₃ := hBound (p + coverUnit i + coverUnit k)
    (fun a => (hStep k (p + coverUnit i) a).trans (by linarith only [hStep i p a, hpBound a]))
  refine ⟨p, hp, ⟨h₀.1, h₁.1, h₂.1, h₃.1⟩, ?_⟩
  have hAt (u : CoverSite)
      (hu : u ∈ B.fineSites width 0 ∧ ∀ a, |u a - z a| ≤ (2 * T.L ^ t : ℕ))
      (hOrig : S.ef (reduceCover (SequenceAverages.N0 S) u) ∈ S.Ω m) :
      sp S.L S.k m ≤ vectorBlockSpacing T (reduceCover (SequenceAverages.N0 T) u) ∧
      T.dF (bc T.toDomSeq (reduceCover (SequenceAverages.N0 T) u)) (reduceCover (SequenceAverages.N0 T) z) ≤
        12 * T.L := by
    have hm' : m ≤ T.k := by rcases hm with h | h <;> omega
    have hmAt : T.ef (reduceCover (SequenceAverages.N0 T) u) ∈ T.Ω m := by
      rcases hm with h | h
      · rw [← h]
        exact (hDomains u hu.1).2 (h ▸ hOrig)
      · simpa only [h, Nat.add_sub_cancel] using (hDomains u hu.1).1
    exact ⟨by rw [hL, hk]; exact regional_spacing_le hm' hmAt,
      observation_cover_stencil_distance T ht u z hu.2 hBall⟩
  intro y hy
  rcases hy with rfl | rfl | hy
  · exact hAt p h₀ (hp ▸ hCorn.1)
  · rw [← reduceCover_step]
    exact hAt _ h₁ (by rw [reduceCover_step, hp]; exact hCorn.2.1)
  · rw [Set.mem_singleton_iff] at hy
    rw [hy, ← reduceCover_step]
    exact hAt _ h₂ (by rw [reduceCover_step, hp]; exact hCorn.2.2.1)

end

end CoreLean.RetainedVariational
