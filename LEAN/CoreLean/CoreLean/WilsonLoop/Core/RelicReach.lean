module

public import CoreLean.WilsonLoop.Core.StepCounts
public import CoreLean.WilsonLoop.Core.RelicCount
public import CoreLean.WilsonLoop.Core.StepBoundaryPart
public import CoreLean.WilsonLoop.Core.LabelBoundarySetting
public import CoreLean.WilsonLoop.Core.StepBoundaryNums

@[expose] public section

/-!
# The reach of the relic terms and the count of the old terms

Core, `lem:relic-reach`(ii), and the count of the near terms in `prop:boundary-potentials`(v): the support of the relic term of a region at the scale `m` has no
site in `Ω_i` for `i ≥ m + 2`, so that the terms of the layer `i` with their cube in a given cube of `π_i` are at the scales `i` and `i - 1`.

* `StepNumbers.IsAdmissible.eR_le_add_two`: `R_j ≤ L R_{j+2}`.
* `Label.disjoint_boundarySupport_relic`: **`lem:relic-reach`(ii).**
* `CoreTerm.sum_bdSet_count_le`: the hypothesis `near_count` of `BoundarySetting` for the boundary terms and the relic terms of a density term.
* `sum_layer_counts_le`: the sum of the counts over the layers.
-/

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid Blocks

/-- **The numbers `R_j` two scales apart** (Core, the proof of `lem:relic-reach`(ii)): `R_j ≤ L R_{j+2}`, if `γ ≤ 2^{-2r}`. -/
theorem StepNumbers.IsAdmissible.eR_le_add_two {s : StepNumbers} {D : ThresholdData} {C : CubeSystem} (h : s.IsAdmissible D C) (hγ : 4 * D.r * Real.log 2 ≤ logInv D.γ) {j : ℕ}
    (hj : j + 2 ≤ C.k) : C.eR j ≤ C.eR (j + 2) + 1 := by
  by_contra hlt
  have hr := D.two_le_r
  have hr0 : 0 < D.r := two_pos.trans_le hr
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hL : (3 : ℝ) ≤ C.L := by exact_mod_cast C.three_le_L
  have hg0 := h.ĝ_pos j (by omega)
  obtain ⟨x, hx⟩ : ∃ x, x = logInv (s.ĝ j) := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = logInv (s.ĝ (j + 2)) := ⟨_, rfl⟩
  have hxγ : 4 * D.r * Real.log 2 ≤ x := hx ▸ hγ.trans (h.logInv_ge (by omega))
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hxγ
  -- the two couplings
  have h1 : s.ĝ (j + 2) ≤ 2 * s.ĝ j := by
    have k1 := h.ĝ_growth j (j + 2) (by omega) hj
    have k2 : (((j + 2 : ℕ) : ℝ) - j) = 2 := by push_cast; ring
    rw [k2] at k1
    have k3 : (1 + D.β₀) * Real.sqrt 2 ≤ 2 := by
      have k4 := mul_le_mul_of_nonneg_right (by linarith only [D.β₀_le] : 1 + D.β₀ ≤ Real.sqrt 2) (Real.sqrt_nonneg 2)
      rwa [Real.mul_self_sqrt two_pos.le] at k4
    exact k1.trans (mul_le_mul_of_nonneg_right k3 hg0.le)
  have h2 : x - 2 * Real.log 2 ≤ y := by
    have k1 := logInv_anti (h.ĝ_pos (j + 2) hj) h1
    rw [logInv_eq, Real.log_mul two_ne_zero hg0.ne'] at k1
    rw [hx, hy, logInv_eq (x := s.ĝ j)]
    linarith only [k1]
  have h3 : x * (1 + -(1 / (2 * D.r))) ≤ y := by
    refine le_trans ?_ h2
    have k1 : 2 * Real.log 2 ≤ x * (1 / (2 * D.r)) := by
      rw [mul_one_div, le_div_iff₀ (by positivity)]
      linarith only [hxγ]
    linarith only [k1]
  have h4 : 1 / (2 * D.r) ≤ 1 := by rw [div_le_one (by positivity)]; linarith only [hr]
  -- Bernoulli's inequality
  have h5 : x ^ D.r * (1 / 2) ≤ y ^ D.r := by
    have k1 := one_add_mul_self_le_rpow_one_add (s := -(1 / (2 * D.r))) (by linarith only [h4]) (p := D.r) (by linarith only [hr])
    have k2 : 1 + D.r * -(1 / (2 * D.r)) = 1 / 2 := by field_simp; norm_num
    rw [k2] at k1
    calc x ^ D.r * (1 / 2) ≤ x ^ D.r * (1 + -(1 / (2 * D.r))) ^ D.r := mul_le_mul_of_nonneg_left k1 (Real.rpow_nonneg hx0.le _)
      _ = (x * (1 + -(1 / (2 * D.r)))) ^ D.r := (Real.mul_rpow hx0.le (by linarith only [h4])).symm
      _ ≤ y ^ D.r := Real.rpow_le_rpow (mul_nonneg hx0.le (by linarith only [h4])) h3 hr0.le
  have h6 : y ^ D.r ≤ (C.L : ℝ) ^ C.eR (j + 2) := hy ▸ (h.R_least (j + 2) hj).1
  have h7 : (C.L : ℝ) ^ (C.eR (j + 2) + 1) < x ^ D.r := by
    by_contra hc
    have k1 := (h.R_least j (by omega)).2 (show logInv (s.ĝ j) ^ D.r ≤ (C.L : ℝ) ^ (C.eR (j + 2) + 1) from hx ▸ not_lt.1 hc)
    omega
  rw [pow_succ] at h7
  have h8 := mul_le_mul_of_nonneg_left hL (pow_nonneg (Nat.cast_nonneg C.L) (C.eR (j + 2)))
  have h9 := Real.rpow_nonneg hx0.le D.r
  linarith only [h5, h6, h7, h8, h9]

/-- **`lem:relic-reach`(ii)**: the support of a term at the scale `m`, whose domain is a cube in a relic region at the scale `m`, has no site in `Ω_i` for `m + 2 ≤ i`. -/
theorem Label.disjoint_boundarySupport_relic {C : CubeSystem} {n : ℕ} {ℓ : Label C n} (hc : ℓ.ConfinedRelics) (hL : 4 ≤ C.L) {r : ℕ × Finset (Site C.size)} (hr : r ∈ ℓ.relics)
    (hk : r.1 ≤ C.k) (hR : r.1 + 2 ≤ n → C.eR r.1 ≤ C.eR (r.1 + 2) + 1) {c : (C.pi r.1 hk).Idx} (hcr : (C.pi r.1 hk).sites c ⊆ r.2) {w k : ℕ} (hw : w ≤ 3)
    (hkR : k ≤ C.R r.1 / 8 + 4) {i : ℕ} (hi : r.1 + 2 ≤ i) (hin : i ≤ n) : Disjoint (ℓ.boundarySupport r.1 hk w k {c}) (ℓ.Ω i) := by
  refine disjoint_left.2 fun x hx hxi => ?_
  obtain ⟨u, hu⟩ : ∃ u, u = C.M * C.L ^ r.1 := ⟨_, rfl⟩
  have hu0 : 0 < u := hu ▸ Nat.mul_pos (pow_pos C.L_pos _) (pow_pos C.L_pos _)
  -- a point of a relic region near `x`
  have hcore : ∀ y ∈ (C.pi r.1 hk).unionSites (enlargeIter w {c}), ∃ z ∈ r.2, dinf y z ≤ w * u := fun y hy => by
    obtain ⟨c', hc', hcy⟩ := mem_enlargeIter.1 (CubeGrid.mem_unionSites.1 hy)
    obtain rfl := mem_singleton.1 hc'
    obtain ⟨z, hz, hyz⟩ := (C.pi r.1 hk).exists_cubeOf_eq_dinf_le hcy.symm
    rw [C.pi_side, ← hu] at hyz
    exact ⟨z, hcr (CubeGrid.mem_sites.2 hz), hyz⟩
  have hnear : ∃ p ∈ ℓ.relics, p.1 ≤ r.1 ∧ ∃ z ∈ p.2, dinf x z ≤ (2 * C.R r.1 + 7) * u := by
    have hR0 : 0 < C.R r.1 := pow_pos C.L_pos _
    rcases ℓ.mem_boundarySupport.1 hx with h | h | ⟨p, hp, h⟩
    · obtain ⟨z, hz, hxz⟩ := hcore x h
      exact ⟨r, hr, le_rfl, z, hz, hxz.trans (Nat.mul_le_mul_right _ (by omega))⟩
    · obtain ⟨⟨y, hy, hxy⟩, -⟩ := ℓ.exists_dinf_le_of_mem_largeLayers h
      obtain ⟨z, hz, hyz⟩ := hcore y hy
      rw [← hu] at hxy
      refine ⟨r, hr, le_rfl, z, hz, (dinf_triangle x y z).trans ((add_le_add hxy hyz).trans ?_)⟩
      rw [← Nat.add_mul]
      exact Nat.mul_le_mul_right _ (by omega)
    · obtain ⟨hp1, hp2, -⟩ := ℓ.mem_nearRelics.1 hp
      obtain ⟨-, ⟨z, hz, -, hxz⟩, -⟩ := ℓ.exists_dinf_le_of_mem_relicLayers hw hp1 hp2 h
      exact ⟨p, hp1, hp2, z, hz, hu ▸ hxz⟩
  obtain ⟨p, hp, hpr, z, hz, hxz⟩ := hnear
  have h1 := hc.2 p hp (r.1 + 2) (by omega) (hi.trans hin) x (antitone_nat_of_succ_le ℓ.Ω_succ_subset hi hxi) z hz
  have h2 : C.M * C.R (r.1 + 2) * C.L ^ (r.1 + 2) = C.L * C.L * C.R (r.1 + 2) * u := by rw [hu, pow_add]; ring
  have h3 : C.R r.1 ≤ C.L * C.R (r.1 + 2) := by
    have k1 : C.L * C.R (r.1 + 2) = C.L ^ (C.eR (r.1 + 2) + 1) := by rw [pow_succ, mul_comm]; rfl
    rw [k1]
    exact Nat.pow_le_pow_right C.L_pos (hR (hi.trans hin))
  have h4 : 2 * C.R r.1 + 8 ≤ C.L * C.L * C.R (r.1 + 2) := by
    have k0 : 1 ≤ C.R (r.1 + 2) := pow_pos C.L_pos _
    have k1 : 4 * (C.L * C.R (r.1 + 2)) ≤ C.L * (C.L * C.R (r.1 + 2)) := Nat.mul_le_mul_right _ hL
    have k2 : 4 * 1 ≤ C.L * C.R (r.1 + 2) := Nat.mul_le_mul hL k0
    rw [Nat.mul_assoc]
    omega
  have h5 := Nat.mul_le_mul_right u h4
  have h6 : (2 * C.R r.1 + 8) * u = (2 * C.R r.1 + 7) * u + u := by ring
  rw [h2] at h1
  omega

/-! ### The sum of the counts over the layers -/

/-- One layer: the number of the cubes and the growth of `R_i` against the decay `ω` of a layer. -/
theorem layer_factor_le {L ω : ℝ} (hL : 1 ≤ L) (hω0 : 0 ≤ ω) (hω : L ^ 12 * ω ≤ 1 / 2) (e : ℕ) : L ^ (9 * e) * (L ^ 3 * ω) ^ (e - 1) ≤ L ^ 9 * (2 * (1 / 2) ^ e) := by
  have hL9 : 1 ≤ L ^ 9 := one_le_pow₀ hL
  rcases e with _ | e
  · simp only [mul_zero, pow_zero, Nat.zero_sub, mul_one]
    linarith only [hL9]
  · have h1 : L ^ (9 * (e + 1)) * (L ^ 3 * ω) ^ (e + 1 - 1) = L ^ 9 * (L ^ 12 * ω) ^ e := by
      rw [Nat.add_sub_cancel, mul_pow, mul_pow, ← pow_mul, ← pow_mul, show 9 * (e + 1) = 9 * e + 9 by ring, show 12 * e = 9 * e + 3 * e by ring, pow_add, pow_add]
      ring
    have h2 : (2 : ℝ) * (1 / 2) ^ (e + 1) = (1 / 2) ^ e := by rw [pow_succ]; ring
    rw [h1, h2]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hω e) (by positivity)

/-- **The sum of the counts over the layers** (Core, the proof of `prop:boundary-potentials`(v)): the numbers `N_i` of the boundary terms and the relic terms, the
latter with the weights `W_m ≤ K L^{5(n-m+1)}`. -/
theorem sum_layer_counts_le {n : ℕ} {L ω B₀ K c : ℝ} (hL : 1 ≤ L) (hω0 : 0 ≤ ω) (hω : L ^ 12 * ω ≤ 1 / 2) (hB₀ : 0 ≤ B₀) (hcK : c ≤ K) (hK : 0 ≤ K) {W : ℕ → ℝ}
    (hW : ∀ m ≤ n, W m ≤ K * L ^ (5 * (n - m + 1))) {Nc : Fin (n + 1) → ℝ} (hNc : ∀ i : Fin (n + 1), Nc i ≤ B₀ * (c + (W i + L ^ 4 * W (i - 1)))) :
    ∑ i : Fin (n + 1), L ^ (4 * (n - (i : ℕ))) * (L ^ 3 * ω) ^ (n - (i : ℕ) - 1) * Nc i ≤ 12 * K * L ^ 23 * B₀ := by
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hterm : ∀ i : Fin (n + 1), L ^ (4 * (n - (i : ℕ))) * (L ^ 3 * ω) ^ (n - (i : ℕ) - 1) * Nc i ≤ 6 * K * L ^ 23 * B₀ * (1 / 2) ^ (n - (i : ℕ)) := fun i => by
    obtain ⟨e, he⟩ : ∃ e, e = n - (i : ℕ) := ⟨_, rfl⟩
    have hi : (i : ℕ) ≤ n := Nat.lt_succ_iff.1 i.2
    rw [← he]
    have h1 : c + (W i + L ^ 4 * W (i - 1)) ≤ 3 * K * L ^ (5 * e + 14) := by
      have k1 : W i ≤ K * L ^ (5 * e + 14) := (hW i hi).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (by omega)) hK)
      have k2 : L ^ 4 * W (i - 1) ≤ K * L ^ (5 * e + 14) := by
        refine (mul_le_mul_of_nonneg_left (hW (i - 1) (by omega)) (by positivity)).trans ?_
        rw [mul_left_comm, ← pow_add]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (by omega)) hK
      have k3 : c ≤ K * L ^ (5 * e + 14) := hcK.trans (le_mul_of_one_le_right hK (one_le_pow₀ hL))
      linarith only [k1, k2, k3]
    have h2 : 0 ≤ L ^ (4 * e) * (L ^ 3 * ω) ^ (e - 1) := by positivity
    calc L ^ (4 * e) * (L ^ 3 * ω) ^ (e - 1) * Nc i ≤ L ^ (4 * e) * (L ^ 3 * ω) ^ (e - 1) * (B₀ * (3 * K * L ^ (5 * e + 14))) :=
          mul_le_mul_of_nonneg_left ((hNc i).trans (mul_le_mul_of_nonneg_left h1 hB₀)) h2
      _ = 3 * K * L ^ 14 * B₀ * (L ^ (9 * e) * (L ^ 3 * ω) ^ (e - 1)) := by rw [show 9 * e = 4 * e + 5 * e by ring, pow_add, pow_add]; ring
      _ ≤ 3 * K * L ^ 14 * B₀ * (L ^ 9 * (2 * (1 / 2) ^ e)) := mul_le_mul_of_nonneg_left (layer_factor_le hL hω0 hω e) (by positivity)
      _ = _ := by ring
  have hgeo : ∑ i : Fin (n + 1), (1 / 2 : ℝ) ^ (n - (i : ℕ)) ≤ 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun j => (1 / 2 : ℝ) ^ (n - j)) (n + 1), ← sum_range_reflect]
    have h1 : ∀ j ∈ range (n + 1), (1 / 2 : ℝ) ^ (n - (n + 1 - 1 - j)) = (1 / 2) ^ j := fun j hj => by
      congr 1; have := mem_range.1 hj; omega
    rw [sum_congr rfl h1]
    exact sum_geometric_two_le _
  refine (sum_le_sum fun i _ => hterm i).trans ?_
  rw [← mul_sum]
  have h1 := mul_le_mul_of_nonneg_left hgeo (by positivity : 0 ≤ 6 * K * L ^ 23 * B₀)
  linarith only [h1]

/-! ### The count of the old terms -/

open Lattices SeqDom SequenceAverages DomainSeq

/-- The largest layer of a set for a sequence and for a label with the same domains up to the order `n`. -/
theorem DomainSeq.topLayer_eq {C : CubeSystem} {n : ℕ} {R₀ : ℕ} [NeZero R₀] {D : DomainSeq C.toScales C.eM C.eM_le_mT R₀} {ℓ : Label C n} (hΩ : ∀ i ≤ n, D.Ω i = ℓ.Ω i)
    (A : Finset (Site C.size)) : D.topLayer n A = ℓ.topLayer A := by
  refine le_antisymm (Finset.sup_le fun x hx => ?_) (Finset.sup_le fun i hi => ?_)
  · have h1 : x ∈ (D.truncate n).Ω (D.oldLayer n x) := (D.truncate n).toDomSeq.mem_sc x
    have h2 : D.oldLayer n x ≤ n := oldLayer_le x
    rw [truncate_Ω_of_le h2, hΩ _ h2] at h1
    exact ℓ.le_topLayer h2 (not_disjoint_iff.2 ⟨x, hx, h1⟩)
  · obtain ⟨hin, hi'⟩ := mem_filter.1 hi
    have hin' : i ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hin)
    obtain ⟨x, hx, hxi⟩ := not_disjoint_iff.1 hi'
    have h1 : x ∈ (D.truncate n).Ω i := by rwa [truncate_Ω_of_le hin', hΩ i hin']
    have h2 : i ≤ D.oldLayer n x := ((D.truncate n).toDomSeq.mem_iff x i).1 h1
    exact h2.trans (le_sup (f := D.oldLayer n) hx)

namespace CoreTerm

variable {N : ℕ} [NeZero N] {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier] {n : ℕ} {t : CoreTerm C G n} {c : DensityConstants C G} {Dc : DensityCouplings N C}
  {R₀ : ℕ} [NeZero R₀] {D : DomainSeq C.toScales C.eM C.eM_le_mT R₀} {hn : n ≤ D.toSeqDom.k}

variable (t D hn) in
/-- The layer of the support of a boundary term or of a relic term. -/
def bdLayer : FinerIdx (S := D.toSeqDom) hn ⊕ {r // r ∈ t.label.relics} → ℕ
  | .inl i => D.topLayer n ((t.action.B i.1 ((Nat.lt_succ_iff.1 i.1.2).trans hn)).support i.2)
  | .inr r => D.topLayer n ((t.relicTerm r.1 r.2).term.support {(t.relicTerm r.1 r.2).cube})

open Classical in
/-- **The count of the old terms** (Core, `eq:countable` and `lem:relic-reach`(ii)): the hypothesis `near_count` of `BoundarySetting`, for weights which vanish at the
boundary terms which vanish identically. -/
theorem sum_bdSet_count_le {Sp : DensitySpaces N C} (ht : t.IsDensityTerm c Dc Sp) (hc : t.HasCountableBoundaryTerms) (hconf : t.label.ConfinedRelics) (hL : 4 ≤ C.L)
    (hR : ∀ m, m + 2 ≤ n → C.eR m ≤ C.eR (m + 2) + 1) (hΩ : ∀ i ≤ n, D.Ω i = t.label.Ω i)
    {w : FinerIdx (S := D.toSeqDom) hn ⊕ {r // r ∈ t.label.relics} → ℝ} {B₀ : ℝ} {W : ℕ → ℝ} (hw : ∀ s, 0 ≤ w s) (hW0 : ∀ m, 0 ≤ W m)
    (hwB : ∀ i, w (.inl i) ≤ B₀) (hwv : ∀ (j : Fin n) X, (t.bFamily j).VanishesAt X → w (.inl ⟨j.succ, X⟩) = 0) (hwW : ∀ r, w (.inr r) ≤ W r.1.1)
    (p : FinerIdx (S := D.toSeqDom) hn ⊕ {r // r ∈ t.label.relics} → Prop) (i : Fin (n + 1)) (Δ : (FinerIdx.grid (S := D.toSeqDom) hn i).Idx) :
    ∑ s ∈ (TermAction.bdSet t.label D hn).filter p with max (t.bdLayer D hn s) (t.action.bdIdx t.label D hn s).1 = (i : ℕ) ∧
      Δ ∈ CubeGrid.cover (FinerIdx.grid (S := D.toSeqDom) hn (t.action.bdIdx t.label D hn s).1) (FinerIdx.grid (S := D.toSeqDom) hn i) (t.action.bdIdx t.label D hn s).2,
        w s * Real.exp (-((kappaC + 1) * (t.action.bdIdx t.label D hn s).size)) ≤ B₀ * (2 * PolymerGrid.D7) + (W i + (C.L : ℝ) ^ 4 * W (i - 1)) := by
  -- the condition of the count
  obtain ⟨cond, hcond⟩ : ∃ cond : FinerIdx (S := D.toSeqDom) hn ⊕ {r // r ∈ t.label.relics} → Prop, ∀ s, cond s ↔ max (t.bdLayer D hn s) (t.action.bdIdx t.label D hn s).1 = (i : ℕ) ∧
      Δ ∈ CubeGrid.cover (FinerIdx.grid (S := D.toSeqDom) hn (t.action.bdIdx t.label D hn s).1) (FinerIdx.grid (S := D.toSeqDom) hn i) (t.action.bdIdx t.label D hn s).2 :=
    ⟨_, fun _ => Iff.rfl⟩
  have hin : (i : ℕ) ≤ n := Nat.lt_succ_iff.1 i.2
  have hnn : ∀ s, 0 ≤ w s * Real.exp (-((kappaC + 1) * (t.action.bdIdx t.label D hn s).size)) := fun s => mul_nonneg (hw s) (Real.exp_pos _).le
  rw [filter_congr fun s _ => (hcond s).symm]
  refine (sum_le_sum_of_subset_of_nonneg (filter_subset_filter cond (filter_subset p _)) fun s _ _ => hnn s).trans ?_
  rw [sum_filter, TermAction.bdSet, sum_disjSum]
  refine add_le_add ?_ ?_
  · -- the boundary terms
    have hj : ∀ j : Fin n, ∑ X ∈ t.label.boundaryDomains j, (if cond (.inl ⟨j.succ, X⟩) then w (.inl ⟨j.succ, X⟩) *
        Real.exp (-((kappaC + 1) * (t.action.bdIdx t.label D hn (.inl ⟨j.succ, X⟩)).size)) else 0) ≤
          B₀ * ∑ X ∈ (Cubes.domains (C.pi ((j : ℕ) + 1) (t.label.succ_le_k j)).num).filter
            (fun X ↦ (j : ℕ) + 1 ≤ i ∧ (t.CountsBoundary i (hin.trans t.label.ord_le) Δ j X ∨ t.CountsRelic i (hin.trans t.label.ord_le) Δ j X)),
              Real.exp (-(kappaC + 1) * (C.pi ((j : ℕ) + 1) (t.label.succ_le_k j)).linSize X) := fun j => by
      rw [← sum_filter, mul_sum, ← sum_filter_ne_zero]
      refine (sum_le_sum_of_subset_of_nonneg (t := (Cubes.domains (C.pi ((j : ℕ) + 1) (t.label.succ_le_k j)).num).filter
            (fun X ↦ (j : ℕ) + 1 ≤ i ∧ (t.CountsBoundary i (hin.trans t.label.ord_le) Δ j X ∨ t.CountsRelic i (hin.trans t.label.ord_le) Δ j X))) (fun X hX => ?_) fun X _ _ => hnn _).trans
        (sum_le_sum fun X hX => ?_)
      · obtain ⟨hX, hne⟩ := mem_filter.1 hX
        obtain ⟨hXd, hXc⟩ := mem_filter.1 hX
        obtain ⟨h1, h2⟩ := (hcond _).1 hXc
        have h3 : max (D.topLayer n ((t.bFamily j).support X)) ((j : ℕ) + 1) = i := h1
        have hv : ¬ (t.bFamily j).VanishesAt X := fun hv => hne (by rw [hwv j X hv, zero_mul])
        refine mem_filter.2 ⟨(mem_filter.1 hXd).1, h3 ▸ le_max_right _ _, Or.inl ⟨hXd, hv, ?_, h2⟩⟩
        rw [DomainSeq.topLayer_eq hΩ] at h3
        exact h3
      · have hXc : IsConn X := mem_domains.1 (mem_filter.1 hX).1
        have h1 : (t.action.bdIdx t.label D hn (.inl ⟨j.succ, X⟩)).size = (C.pi ((j : ℕ) + 1) (t.label.succ_le_k j)).linSize X := by
          have k1 : (t.action.bdIdx t.label D hn (.inl ⟨j.succ, X⟩)).size = _ :=
            CubeGrid.linSize_eq_size (FinerIdx.grid (S := D.toSeqDom) hn j.succ) (X := X) hXc
          rw [k1, CubeGrid.linSize_eq_size _ hXc]
          rfl
        rw [h1, neg_mul]
        exact mul_le_mul_of_nonneg_right (hwB _) (Real.exp_pos _).le
    have h1 : ∑ x ∈ TermAction.bIdx t.label D hn, (if cond (.inl x) then w (.inl x) * Real.exp (-((kappaC + 1) * (t.action.bdIdx t.label D hn (.inl x)).size)) else 0) =
        ∑ j : Fin n, ∑ X ∈ t.label.boundaryDomains j, (if cond (.inl ⟨j.succ, X⟩) then w (.inl ⟨j.succ, X⟩) *
          Real.exp (-((kappaC + 1) * (t.action.bdIdx t.label D hn (.inl ⟨j.succ, X⟩)).size)) else 0) := by
      rw [TermAction.bIdx, sum_sigma, Fin.sum_univ_succ]
      exact (congrArg (· + _) sum_empty).trans (zero_add _)
    rw [h1]
    refine (sum_le_sum fun j _ => hj j).trans ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (hc i hin Δ) ((hw _).trans (hwB ⟨0, ∅⟩))
  · -- the relic terms
    have hsub : ∀ r (hr : r ∈ t.label.relics), (C.pi r.1 (t.label.relic_scale_le_k hr)).sites (t.relicTerm r hr).cube ⊆ r.2 := fun r hr => CubeGrid.mem_inner.1 (ht.relic_cube r hr).1
    have hlay : ∀ r ∈ t.label.relics.attach, t.bdLayer D hn (.inr r) ≤ (t.action.relicIdx t.label D hn r).1 + 1 := fun r _ => by
      obtain ⟨ρ', hb, -⟩ := ht.relic r.1 r.2
      show D.topLayer n ((t.relicTerm r.1 r.2).term.support {(t.relicTerm r.1 r.2).cube}) ≤ r.1.1 + 1
      rw [DomainSeq.topLayer_eq hΩ]
      refine Finset.sup_le fun l hl => ?_
      obtain ⟨hl1, hl2⟩ := mem_filter.1 hl
      by_contra hlt
      rw [hb.support_eq _ (Set.mem_singleton _)] at hl2
      exact hl2 (Label.disjoint_boundarySupport_relic hconf hL r.2 _ (hR r.1.1) (hsub r.1 r.2) (by rcases hb.width_eq with h | h <;> rw [h]; norm_num) hb.range_le
        (not_le.1 hlt) (Nat.lt_succ_iff.1 (mem_range.1 hl1)))
    have hinj : Set.InjOn (t.action.relicIdx t.label D hn) (t.label.relics.attach : Set {r // r ∈ t.label.relics}) := by
      rintro ⟨⟨m, X⟩, hr⟩ - ⟨⟨m', X'⟩, hr'⟩ - h
      obtain rfl : m = m' := congrArg (fun q : FinerIdx (S := D.toSeqDom) hn => (q.1 : ℕ)) h
      have h2 : (t.relicTerm _ hr).cube = (t.relicTerm _ hr').cube := singleton_injective (eq_of_heq (Sigma.mk.inj h).2)
      by_contra hne
      have h3 := t.label.relic_disjoint _ hr _ hr' fun h => hne (Subtype.ext h)
      have h4 := CubeGrid.centre_mem_sites (g := C.pi m (t.label.relic_scale_le_k hr)) (t.relicTerm _ hr).cube
      exact disjoint_left.1 h3 (hsub _ hr h4) (hsub _ hr' (h2 ▸ h4))
    have h1 := sum_relic_count_le (S := D.toSeqDom) (T := t.label.relics.attach) (idx := t.action.relicIdx t.label D hn) (fun r _ => ⟨_, rfl⟩) hinj hlay hW0
      (w := fun r => w (.inr r)) (fun r _ => hwW r) i Δ
    refine le_trans ?_ h1
    rw [sum_filter]
    refine sum_le_sum fun r _ => ?_
    by_cases hr : cond (.inr r)
    · rw [ite_eq_left hr]
      exact (mul_le_of_le_one_right (hw _) (Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg (by have := kappaC_pos; linarith only [this]) (FinerIdx.size_nonneg _))))).trans_eq
        (ite_eq_left ((hcond _).1 hr)).symm
    · rw [ite_eq_right hr]
      exact (ite_eq_right fun h => hr ((hcond _).2 h)).symm.le

end CoreTerm

/-! ### The numbers for small couplings -/

/-- **The number `𝒩_X` of a relic region** (Core, `def:other-terms`(iii)) against the number `R_{n+1}` of the step: `ℓ_m² ≤ R_m` and `R_m ≤ L^{n-m+1}R_{n+1}`. -/
theorem StepNumbers.IsAdmissible.relicCount_le {s : StepNumbers} {D : ThresholdData} {C : CubeSystem} (h : s.IsAdmissible D C) (hγ : 1 ≤ logInv D.γ) {m n : ℕ} (hmn : m ≤ n)
    (hn : n + 1 ≤ C.k) : relicCount C s.ĝ m ≤ 2 * PolymerGrid.D7 * 104 ^ 4 * (C.R (n + 1) : ℝ) ^ 5 * (C.L : ℝ) ^ (5 * (n - m + 1)) := by
  have hmk : m ≤ C.k := by omega
  have h1 : 1 ≤ logInv (s.ĝ m) := hγ.trans (h.logInv_ge hmk)
  have h2 : logInv (s.ĝ m) ^ 2 ≤ (C.R m : ℝ) := by
    have k1 : logInv (s.ĝ m) ^ D.r ≤ (C.R m : ℝ) := by
      rw [show C.R m = C.L ^ C.eR m from rfl, Nat.cast_pow]
      exact (h.R_least m hmk).1
    refine le_trans ?_ k1
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le h1 D.two_le_r
  have h3 : (C.R m : ℝ) ≤ (C.L : ℝ) ^ (n - m + 1) * C.R (n + 1) := by
    have k1 : (C.R m : ℝ) ≤ ((C.L * C.R (n + 1) * C.L ^ (n - m) : ℕ) : ℝ) := by exact_mod_cast C.R_le_pow_mul hmn hn
    refine k1.trans (le_of_eq ?_)
    push_cast
    ring
  have h4 : Real.log ((s.ĝ m ^ 2)⁻¹) = logInv (s.ĝ m) := by rw [logInv, inv_pow]
  have hD := PolymerGrid.D7_pos
  have hR0 : (0 : ℝ) ≤ C.R m := Nat.cast_nonneg _
  unfold relicCount
  rw [h4]
  calc 2 * PolymerGrid.D7 * (104 * (C.R m : ℝ)) ^ 4 * logInv (s.ĝ m) ^ 2 ≤ 2 * PolymerGrid.D7 * (104 * (C.R m : ℝ)) ^ 4 * C.R m := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = 2 * PolymerGrid.D7 * 104 ^ 4 * (C.R m : ℝ) ^ 5 := by ring
    _ ≤ 2 * PolymerGrid.D7 * 104 ^ 4 * ((C.L : ℝ) ^ (n - m + 1) * C.R (n + 1)) ^ 5 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR0 h3 5) (by positivity)
    _ = _ := by rw [mul_pow, ← pow_mul, mul_comm (n - m + 1) 5]; ring

open Filter in
/-- **The near terms of a step for small `γ`** (Core, the proof of `prop:boundary-potentials`(v)): the numbers `R_j`, and the sum of the near terms, whose factor
`e^{-δ₅d₀/(4L^n)}`, `d₀ = 4MR_{n+1}a_{n+1}`, outweighs the weights of the relic terms. -/
theorem exists_gamma_near (D : ThresholdData) {δ : ℝ} (hδ : 0 < δ) (L : ℕ) :
    ∃ γ₅ : ℝ, 0 < γ₅ ∧ γ₅ < 1 ∧ ∀ (γ : ℝ) (hγ : 0 < γ), γ ≤ γ₅ → ∀ {s : StepNumbers} {C : CubeSystem}, s.IsAdmissible { D with γ := γ, γ_pos := hγ } C → C.L = L →
      (∀ j, j + 2 ≤ C.k → C.eR j ≤ C.eR (j + 2) + 1) ∧ (∀ j ≤ C.k, 11 ≤ C.R j) ∧ ∀ {n : ℕ}, n + 1 ≤ C.k → ∀ {S : SeqDom}, S.L = C.L → ∀ {F : RetainedUnit.WalkNums}, F.δ = δ →
        (L : ℝ) ^ 12 * layerOmega S F ≤ 1 / 2 → ∀ {B₀ : ℝ}, 0 ≤ B₀ → ∀ {Nc : Fin (n + 1) → ℝ},
          (∀ i : Fin (n + 1), Nc i ≤ B₀ * (2 * PolymerGrid.D7) + (B₀ * relicCount C s.ĝ i + (C.L : ℝ) ^ 4 * (B₀ * relicCount C s.ĝ (i - 1)))) →
            nearFactor S n F (4 * Label.reach C n) * ∑ i : Fin (n + 1), (S.L : ℝ) ^ (4 * (n -
                (i : ℕ))) * ((S.L : ℝ) ^ 3 * layerOmega S F) ^ (n - (i : ℕ) - 1) * Nc i ≤ B₀ := by
  have hD := PolymerGrid.D7_pos
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = 12 * (2 * PolymerGrid.D7 * 104 ^ 4) * (L : ℝ) ^ 23 := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  have hev : ∀ᶠ x : ℝ in atTop, A * (x ^ 5 * Real.exp (-(δ / 8) * x)) ≤ 1 := by
    have h1 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 5 (δ / 8) (by linarith only [hδ])).const_mul A
    rw [mul_zero] at h1
    filter_upwards [h1.eventually_le_const zero_lt_one] with x hx
    rwa [show x ^ (5 : ℝ) = x ^ (5 : ℕ) by exact_mod_cast Real.rpow_natCast x 5] at hx
  obtain ⟨γ₀, h0, h1, h2⟩ := exists_gamma_of_eventually (P := fun ℓ => (∀ x, ℓ ≤ x → A * (x ^ 5 * Real.exp (-(δ / 8) * x)) ≤ 1) ∧ 11 ≤ ℓ ∧ 4 * D.r * Real.log 2 ≤ ℓ)
    ((eventually_forall_ge_atTop.2 hev).and ((eventually_ge_atTop _).and (eventually_ge_atTop _)))
  refine ⟨γ₀, h0, h1, fun γ hγ hγ0 {s C} hs hCL => ?_⟩
  obtain ⟨-, k2, k3⟩ := h2 γ hγ hγ0
  have hRℓ : ∀ j ≤ C.k, logInv (s.ĝ j) ≤ C.R j := fun j hj => by
    have k4 : 11 ≤ logInv (s.ĝ j) := k2.trans (hs.logInv_ge hj)
    have k5 : logInv (s.ĝ j) ^ D.r ≤ (C.R j : ℝ) := by
      rw [show C.R j = C.L ^ C.eR j from rfl, Nat.cast_pow]
      exact (hs.R_least j hj).1
    refine le_trans ?_ k5
    exact Real.self_le_rpow_of_one_le (by linarith only [k4]) (by linarith only [D.two_le_r])
  refine ⟨fun j hj => hs.eR_le_add_two k3 hj, fun j hj => ?_,
      fun {n} hn {S} hSL {F} hFδ hω {B₀} hB₀ {Nc} hNc => ?_⟩
  · exact_mod_cast (k2.trans (hs.logInv_ge hj)).trans (hRℓ j hj)
  · subst hCL
    obtain ⟨R, hR⟩ : ∃ R : ℝ, R = C.R (n + 1) := ⟨_, rfl⟩
    have hR0 : 0 ≤ R := hR ▸ Nat.cast_nonneg _
    have hL1 : (1 : ℝ) ≤ C.L := by exact_mod_cast C.L_pos
    have hR1 : 1 ≤ R := by rw [hR]; linarith only [k2.trans (hs.logInv_ge hn), hRℓ (n + 1) hn]
    have h3 : A * (R ^ 5 * Real.exp (-(δ / 8) * R)) ≤ 1 := by
      have k4 := h2 (s.ĝ (n + 1)) (hs.ĝ_pos (n + 1) hn) ((hs.ĝ_le (n + 1) hn).trans hγ0)
      exact k4.1 R (hR ▸ hRℓ (n + 1) hn)
    have h4 := sum_layer_counts_le (n := n) (L := (C.L : ℝ)) (ω := layerOmega S F) (B₀ := B₀) (K :=
        2 * PolymerGrid.D7 * 104 ^ 4 * R ^ 5) (c := 2 * PolymerGrid.D7)
      (W := relicCount C s.ĝ) (Nc := Nc) hL1 (Real.exp_pos _).le hω hB₀
      (by
        have k4 : (1 : ℝ) ≤ 104 ^ 4 * R ^ 5 := one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hR1)
        have k5 := mul_le_mul_of_nonneg_left k4 (by positivity : 0 ≤ 2 * PolymerGrid.D7)
        linarith only [k5])
      (by positivity) (fun m hm => hR ▸ hs.relicCount_le ((by norm_num : (1 : ℝ) ≤ 11).trans k2) hm hn) (fun i => (hNc i).trans_eq (by ring))
    -- the factor of the near terms
    have h5 : nearFactor S n F (4 * Label.reach C n) ≤ Real.exp (-(δ / 8) * R) := by
      have hM : (1 : ℝ) ≤ C.M := by exact_mod_cast (show 0 < C.M from pow_pos C.L_pos _)
      have hLn : (0 : ℝ) < (C.L : ℝ) ^ n := by positivity
      have k4 : (((4 * Label.reach C n : ℕ) : ℝ) / (S.L : ℝ) ^ n) = 4 * (C.M * C.L * R) := by
        rw [hSL, hR, Label.reach]
        push_cast
        rw [pow_succ]
        field_simp
      have k5 : R ≤ C.M * C.L * R := le_mul_of_one_le_left hR0 (one_le_mul_of_one_le_of_one_le hM hL1)
      unfold nearFactor
      rw [k4, hFδ]
      refine Real.exp_le_exp.2 ?_
      have k6 := mul_le_mul_of_nonneg_left k5 (by linarith only [hδ] : 0 ≤ δ / 8)
      linarith only [k6]
    rw [hSL]
    refine (mul_le_mul_of_nonneg_left h4 (Real.exp_pos _).le).trans ?_
    refine (mul_le_mul_of_nonneg_right h5 (by positivity)).trans ?_
    have h6 := mul_le_mul_of_nonneg_right h3 hB₀
    rw [hA, one_mul] at h6
    refine le_trans (le_of_eq ?_) h6
    ring

end WilsonLoop

end CoreLean

end
