module

public import CoreLean.WilsonLoop.Core.JoinedUsers
public import CoreLean.WilsonLoop.Core.RTermsLink
public import CoreLean.WilsonLoop.Core.StepTorusFamilies

@[expose] public section

/-!
# The `𝐑`-terms of the step on the torus

Core, `prop:step-r-family`, proof of `thm:step-density`: the old `𝐑`-terms of a density which the step does not collect, the operators of the walks, the source, and the numbers of the new terms, for the
step on the torus.

* `StepWorld.exists_oldRTerms`: the old terms.
* `StepWorld.exists_torusStep`: **the step on the torus exists**.
-/

open Set Filter

open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices Blocks SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal MultiscaleAverages RetainedGauge RetainedUnit RetainedVariational RetainedSmallField PairConcrete
  WalkFamilies

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {Φ : StepFrame C G} {n : ℕ} {Rf : ∀ j (hj : j ≤ C.k), RTermFamily N (C.pi j hj)}

omit [CompactSpace G.carrier] in
/-- A bounded family on a lattice with the same number of sites is bounded, for a grid of translations with the same side. -/
theorem RTermFamily.IsBounded.castGrid_side {m m' : ℕ} [NeZero m] [NeZero m'] {π r : CubeGrid m} {R : RTermFamily N π} {𝔘 : (X : Finset π.Idx) → Set (PairOn N (R.sites X))} {ϱ κ : ℝ}
    (hR : R.IsBounded G 𝔘 r ϱ κ) (e : m = m') (π' : CubeGrid m') (hs : π'.side = π.side) :
    ∃ (𝔘' : (X : Finset π'.Idx) → Set (PairOn N ((R.castGrid e π' hs).sites X))) (r' : CubeGrid m'), (R.castGrid e π' hs).IsBounded G 𝔘' r' ϱ κ ∧ r'.side = r.side := by
  subst e
  obtain rfl := CubeGrid.eq_of_side hs
  exact ⟨𝔘, r, hR, rfl⟩

/-- **The old `𝐑`-terms of a step**, those which the steps before it have not collected (`n < j + D_j`), with one number `Λ` for the weights of the coordinates at the trivial pair. -/
theorem StepWorld.exists_oldRTerms (𝒲 : StepWorld Φ) (hk : n < C.k) {ϱ : Density C G n} (h : Φ.IsStepDensity Rf ϱ) :
    0 < Φ.oldWeight n ∧ ∃ old : OldRTerms Φ.c.hG Φ.D₀.toSeqDom (n := n) hk.le 𝒲.F.β Φ.c.κ (Φ.oldWeight n) fun j => Φ.c.ϱ j,
      (∀ j : Fin (n + 1), old.R j = (Rf j ((Nat.lt_succ_iff.1 j.2).trans hk.le)).castGrid Φ.D₀.size_eq_N0 (FinerIdx.grid (S := Φ.D₀.toSeqDom) hk.le j) rfl) ∧
      (∀ i : FinerIdx (S := Φ.D₀.toSeqDom) (n := n) hk.le, i ∈ old.T ↔ Cubes.IsConn i.2 ∧ i.2.Nonempty ∧ 1 ≤ (i.1 : ℕ) ∧ n < i.1 + Φ.c.collection.depth C i.1) ∧
      old.side = (C.r (n + 1) hk).side ∧ (old.T.Nonempty → ∃ i ∈ old.T, Φ.oldWeight n ≤ 𝒲.rn.K.CΛ / (𝒲.rn.K.c * (Φ.s.α₀ i.1 / 𝒲.rn.K.f))) := by
  let W : ℕ → ℝ := fun j => 2 ^ 31 * Real.sqrt N * (C.L : ℝ) ^ 3 * Φ.ρ.CJ / (Φ.ρ.c * min (Φ.ρ.ρ₀ j) (Φ.ρ.ρ₀ (j + 1)))
  let T : Finset (FinerIdx (S := Φ.D₀.toSeqDom) (n := n) hk.le) :=
    Finset.univ.filter fun i => Cubes.IsConn i.2 ∧ i.2.Nonempty ∧ 1 ≤ (i.1 : ℕ) ∧ n < i.1 + Φ.c.collection.depth C i.1
  have hT : ∀ i, i ∈ T ↔ Cubes.IsConn i.2 ∧ i.2.Nonempty ∧ 1 ≤ (i.1 : ℕ) ∧ n < i.1 + Φ.c.collection.depth C i.1 := fun i =>
    ⟨fun hi => (Finset.mem_filter.1 hi).2, fun hi => Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩
  have hL0 : (0 : ℝ) < C.L := by exact_mod_cast C.L_pos
  have hW : ∀ j, 0 < W j := fun j => by
    have h1 : 0 < Φ.ρ.CJ := zero_lt_one.trans_le 𝒲.classes.valid.one_le_CJ
    have h2 : 0 < Real.sqrt N := Real.sqrt_pos.2 (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N))
    have h3 : 0 < min (Φ.ρ.ρ₀ j) (Φ.ρ.ρ₀ (j + 1)) := lt_min (𝒲.rn.ρ₀_pos _) (𝒲.rn.ρ₀_pos _)
    have h4 := 𝒲.rn.c_pos
    positivity
  obtain ⟨Λ, hΛe, hΛ, hΛT, hΛK⟩ : ∃ Λ : ℝ, Λ = Φ.oldWeight n ∧ 0 < Λ ∧ (∀ i ∈ T, W i.1 ≤ Λ) ∧ (T.Nonempty → ∃ i ∈ T, Λ ≤ 𝒲.rn.K.CΛ / (𝒲.rn.K.c * (Φ.s.α₀ i.1 / 𝒲.rn.K.f))) := by
    have hsc : ∀ i ∈ T, (i.1 : ℕ) ∈ Φ.oldScales n := fun i hi => Finset.mem_filter.2 ⟨Finset.mem_range.2 i.1.2, ((hT i).1 hi).2.2⟩
    by_cases hne : (Φ.oldScales n).Nonempty
    · obtain ⟨j, hj, hmax⟩ := (Φ.oldScales n).exists_mem_eq_sup' hne W
      obtain ⟨hj1, hj2⟩ := Finset.mem_filter.1 hj
      have hjn := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj1)
      have e : Φ.oldWeight n = (Φ.oldScales n).sup' hne W := dite_eq_left hne
      refine ⟨W j, (e.trans hmax).symm, hW _, fun i hi => hmax ▸ Finset.le_sup' W (hsc i hi), fun _ => ?_⟩
      exact ⟨⟨⟨j, Nat.lt_succ_iff.2 hjn⟩, {fun _ => 0}⟩, (hT _).2 ⟨Cubes.isConn_singleton _, Finset.singleton_nonempty _, hj2⟩, 𝒲.rn.weights_le j (hjn.trans_lt hk)⟩
    · have e : Φ.oldWeight n = 1 := dite_eq_right hne
      exact ⟨1, e.symm, one_pos, fun i hi => absurd ⟨_, hsc i hi⟩ hne, fun ⟨i, hi⟩ => absurd ⟨_, hsc i hi⟩ hne⟩
  subst hΛe
  have hfam : ∀ i ∈ T, Φ.IsRFamily ((Nat.lt_succ_iff.1 i.1.2).trans hk.le) (Rf i.1 ((Nat.lt_succ_iff.1 i.1.2).trans hk.le)) := fun i hi =>
    h.rFamilies i.1 _ ((hT i).1 hi).2.2.1 (Nat.lt_succ_iff.1 i.1.2)
  refine ⟨hΛ, {
    T := T
    R := fun j => (Rf j ((Nat.lt_succ_iff.1 j.2).trans hk.le)).castGrid Φ.D₀.size_eq_N0 (FinerIdx.grid (S := Φ.D₀.toSeqDom) hk.le j) rfl
    side := (C.r (n + 1) hk).side
    mem := fun i hi => ⟨Cubes.mem_domains.2 ((hT i).1 hi).1, ((hT i).1 hi).2.2.1⟩
    bounded := fun i hi => by
      obtain ⟨𝔘, r, h1, h2⟩ := (hfam i hi).bounded.castGrid_side Φ.D₀.size_eq_N0 (FinerIdx.grid (S := Φ.D₀.toSeqDom) hk.le i.1) rfl
      exact ⟨𝔘, r, h1, h2 ▸ 𝒲.rn.r_dvd n hk i.1 (Nat.lt_succ_iff.1 i.1.2) ((hT i).1 hi).2.2.1⟩
    isOpen := fun i hi => (hfam i hi).openDomains.castGrid Φ.D₀.size_eq_N0 _ rfl
    triv := fun i hi hlt => ?_ }, fun _ => rfl, hT, rfl, hΛK⟩
  -- the terms near the trivial pair
  obtain ⟨𝔘, r, h1, -⟩ := (hfam i hi).bounded.castGrid_side Φ.D₀.size_eq_N0 (FinerIdx.grid (S := Φ.D₀.toSeqDom) hk.le i.1) rfl
  have hX : i.2 ∈ Cubes.domains (FinerIdx.grid (S := Φ.D₀.toSeqDom) hk.le i.1).num := Cubes.mem_domains.2 ((hT i).1 hi).1
  have hM : 1 ≤ C.eM := by
    have h2 := 𝒲.block_le
    have h3 : 1 ≤ C.L ^ 𝒲.ν.mc := Nat.one_le_pow _ _ C.L_pos
    by_contra h4
    rw [show C.eM = 0 by omega, pow_zero] at h2
    have h5 := Nat.mul_le_mul_left (2 * (27 + C.L)) h3
    omega
  have h2 := h1.trivTerm (hG := Φ.c.hG) (Q := Φ.Q₀) (ρ := Φ.ρ) (𝓡 := Φ.roots) (Y := i.dom) (j := i.1) (Ω := fun _ => univ) hX h1.sites_subset
    (fun P F hP hj hΩ hPX => (hfam i hi).defined.mem_pairSet (i := i) 𝒲.classes.le_L 𝒲.classes.valid h1 hX rfl (fun _ _ _ _ _ _ => mem_univ _) (fun _ _ _ _ => mem_univ _) P F hP hj hΩ hPX)
    𝒲.classes.complex 𝒲.classes.le_L hM 𝒲.classes.valid 𝒲.rn.ρ₀_pos 𝒲.rn.c_pos ((Nat.succ_le_of_lt hlt).trans hk.le) (k' := C.k)
    (trivialRoot_mem_stepRoots _ Φ.c.hG (S := Φ.D₀.toSeqDom) le_rfl) ((Nat.succ_le_of_lt hlt).trans hk.le) rfl fun _ _ => subset_rfl
  rw [𝒲.rn.β_eq] at h2
  exact ⟨_, StepRadii.trivWeights_le (S := Φ.D₀.toSeqDom) 𝒲.classes.valid 𝒲.rn.c_pos 𝒲.rn.c_le (lt_min (𝒲.rn.ρ₀_pos _) (𝒲.rn.ρ₀_pos _)) (min_le_left _ _) (min_le_right _ _) (hΛT i hi), h2⟩

/-- **The operators of the walks of the step on the torus** at the trivial field. -/
theorem StepWorld.exists_stepObjs_torus (𝒲 : StepWorld Φ) (hk : n < C.k) (𝒯 : 𝒲.Torus n) (htriv : 𝒯.geo.D.U = fun _ _ => 1) (hΩD : 𝒯.ΩD = univ) (htor : 𝒯.geo.IsTorus)
    {𝒞 : StepCouplings Φ.ref 𝒯.geo Φ.c.ᾱ₀ Φ.c.ᾱ₁ 𝒲.E₁} (X : FluctStep (𝒲.𝔫.withThreshold (5 / 3 * Φ.s.ϑ n)) 𝒯.geo 𝒞) :
    Nonempty (StepObjs Φ.c.hG 𝒲.𝔫.rM 𝒲.F 𝒯.geo.step.lt_k X.hmw X.hC 𝒯.geo.ΩD 𝒯.geo.Q 𝒯.geo.D.U 𝒲.𝔫.γ 𝒲.rn.Bv 𝒲.rn.κp 𝒲.rn.c₁₂ 𝒲.rn.C₁₉ 𝒲.rn.a₃ 𝒲.rn.a₅ 𝒲.cloc 𝒲.rn.C₁₇) := by
  have hs := 𝒲.numbers.P_eq
  have hL49 : 49 ≤ C.L := 𝒲.L_eq ▸ 𝒲.L49
  have hϱ : Φ.Q₀.P.ϱ ≤ Φ.Q₀.layer.ϱb := by
    rw [hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, 𝒲.numbers.layer_eq]
    exact 𝒲.ϱ_le
  have hmc : 2 * (27 + C.L) * C.L ^ Φ.Q₀.mc ≤ C.L ^ C.eM := by
    rw [𝒲.numbers.mc_eq]
    exact 𝒲.block_le
  have hLM : C.L ≤ C.L ^ C.eM :=
    calc C.L ≤ 2 * (27 + C.L) * C.L ^ 𝒲.ν.mc := (by omega : C.L ≤ 2 * (27 + C.L)).trans (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ C.L_pos))
      _ ≤ C.L ^ C.eM := 𝒲.block_le
  have hcells : 𝒯.geo.ΩD = univ := hΩD
  have hgrid : ∀ hM hR, GridDirichlet (walkSeq 𝒯.geo.S n 𝒲.𝔫.mw X.hmw X.hC) hM hR 𝒯.geo.ΩD := fun hM hR =>
    RetainedUnit.gridDirichlet_reblock (oldSeq 𝒯.geo.S n) 𝒲.𝔫.mw X.hmw X.hmw le_rfl X.hC (Or.inl hcells) hM hR
  have hcrit : CriticalField 𝒯.geo.S Φ.c.hG 𝒯.geo.D.U := 𝒯.geo.critical ((by omega : 3 ≤ C.L).trans hLM) (Nat.mul_le_mul ((by norm_num : 2 ≤ 27).trans 𝒲.R27) hLM)
  have hreg : RetainedBaseFieldBounds (S := 𝒯.geo.S) Φ.c.hG univ 𝒯.geo.D.U 𝒲.cloc := by
    have key : ∀ W', 𝒯.geo.W = W' → RetainedBaseFieldBounds (S := 𝒯.geo.S) Φ.c.hG W' 𝒯.geo.D.U 𝒲.cloc := by
      rintro _ rfl
      exact 𝒯.geo.field_bounds
    exact key univ htor.W_eq
  have hz : current (aC (walkSeq 𝒯.geo.S n 𝒲.𝔫.mw X.hmw X.hC)) Φ.c.hG 𝒯.geo.D.U = 0 := by
    rw [htriv]
    exact current_oneC _ _
  haveI : Fact (𝒯.geo.S.IsWide 𝒯.geo.ΩD) := ⟨𝒯.geo.isWide⟩
  exact 𝒲.rn.objs 𝒯.geo.S n 𝒲.L_eq rfl 𝒯.geo.step.lt_k 𝒲.wide 𝒲.R27 𝒯.geo.step.empty X.hmw X.hC 𝒯.geo.ΩD hgrid 𝒯.geo.Q hs hϱ hmc 𝒲.rn.β_eq univ (isWalkSupport_univ _ _ _ _ _)
    (fun _ _ _ _ => mem_univ _) 𝒯.geo.D.U 𝒯.geo.D.U_G hreg hcrit ((congrArg _ hz).trans (map_zero _))

/-- **The step on the torus exists** (`thm:small-field-step`, `thm:collected-step`, `prop:step-r-family`), over the reference sequence of the step. -/
theorem StepWorld.exists_torusStep_of (𝒲 : StepWorld Φ) (hk : n < C.k) (hD : Φ.D₀ = .torus C.toScales C.eM C.eM_le_mT Φ.R₁ (n + 1) hk) {ϱ : Density C G n} (h : Φ.IsStepDensity Rf ϱ) :
    Nonempty (TorusStep 𝒲 hk Rf ϱ.couplings) := by
  obtain ⟨𝒯, htriv, hε, hΩD, htor⟩ := 𝒲.exists_torus hk hD
  obtain ⟨T, hTE⟩ := 𝒲.exists_regularTerms_torus hk h
  obtain ⟨𝒞, hg, hT, hβ, hℓ⟩ := 𝒲.exists_couplings_torus hk h 𝒯 T hTE
  have hE : Φ.c.E₀ ≤ 𝒲.E₁ := by linarith only [𝒲.two_mul_le, 𝒲.E₀_pos]
  obtain ⟨hfull, X₀, hcut, hE₀new, hstep, hgain, hself⟩ := 𝒲.exists_step_torus hk 𝒯 htriv hε htor 𝒞 hg T hT hE
  obtain ⟨𝒞₁, hg₁, hβ₁, hT₁, hargs, hover, hset, X₁, hX₁, Tg, hTg⟩ := 𝒲.exists_gain_torus hk h 𝒯 𝒞 hℓ hβ T hT hTE hE X₀ hgain hself
  have hg₁' : 𝒞₁.g = Φ.s.g n := hg₁.trans hg
  have hcut₁ : ∀ b s, X₁.cut.χ b s = if s < Φ.s.ϑ n then 1 else 0 := fun b s => by rw [hX₁]; exact hcut b s
  have hg0 : 0 < Φ.s.g n := 𝒲.g_pos n hk.le
  have hϑ : 0 < 5 / 3 * Φ.s.ϑ n := 𝒲.thr_pos n hk
  have e35 : 3 / 5 * (5 / 3 * Φ.s.ϑ n) = Φ.s.ϑ n := by ring
  have hs := 𝒲.numbers.P_eq
  have hL49 : 49 ≤ C.L := 𝒲.L_eq ▸ 𝒲.L49
  have hLr : (𝒲.R₀.L : ℝ) = C.L := congrArg Nat.cast 𝒲.L_eq.symm
  have hL1 : (49 : ℝ) ≤ C.L := by exact_mod_cast hL49
  have hα₀ := 𝒲.ᾱ₀_pos
  have hα₁ := 𝒲.ᾱ₁_pos
  -- the new regular terms with the better rate
  have hrate : StepTerms Φ.Q₀ (n + 1) Φ.c.ᾱ₀ Φ.c.ᾱ₁ Φ.c.E₀ (23 / 20 * Φ.c.κ) (X₀.newE (𝒲.pot hk) Φ.Q₀.Br 𝒲.Br_eq) := by
    have h1 : X₀.Sharp := fun b s => by rw [hcut b s]; exact if_congr (iff_of_eq (congrArg (s < ·) e35.symm)) rfl rfl
    have h2 : 2 ^ 11 * X₀.epsS ≤ PolymerGrid.c7 * Real.exp (-(15 / 4 * Φ.c.κ)) := by
      have h3 := 𝒲.thr_sharp n hk
      rw [← hg] at h3
      exact h3
    refine { hstep.terms with bound := fun Z hZ z hz q hq => ?_ }
    refine (hstep.rate h1 h2 Z hZ z hz q hq).trans ?_
    rw [neg_mul]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    exact (congrArg (Real.exp (9 / 4 * Φ.c.κ) * ·) hE₀new).trans_le 𝒲.E'_le
  -- the operators and the source
  obtain ⟨O⟩ := 𝒲.exists_stepObjs_torus hk 𝒯 htriv hΩD htor X₁
  -- the numbers of the new terms
  have hfit : 𝒲.rn.K.Fits X₁ (Φ.s.ϑ n) (Φ.s.g n) :=
    { L_eq := 𝒲.rn.L_eq.symm, mM_eq := 𝒲.rn.mM_eq.symm, L₀_eq := 𝒲.L_eq.symm.trans 𝒲.rn.L_eq.symm, mM₀_eq := 𝒲.rn.mM_eq.symm, κ_eq := 𝒲.rn.κ_eq.symm, E₀_eq := 𝒲.rn.E₀_eq.symm
      α₀_eq := 𝒲.rn.ᾱ₀_eq.symm, α₁_eq := 𝒲.rn.ᾱ₁_eq.symm, cA_eq := 𝒲.rn.cA_eq.symm, CA_eq := 𝒲.rn.CA_eq.symm, C₁₀_eq := 𝒲.rn.C₁₀_eq.symm, q_eq := 𝒲.rn.q_eq.symm
      csp_eq := 𝒲.rn.csp_eq.symm, cG_eq := 𝒲.rn.cG_eq.symm, γF_eq := 𝒲.rn.γF_eq.symm, C₁₈_eq := 𝒲.rn.C₁₈_eq.symm, εf_eq := rfl, g_eq := hg₁'
      sharp := fun b s => by rw [hcut₁ b s]; exact if_congr (iff_of_eq (congrArg (s < ·) e35.symm)) rfl rfl
      βd_eq := by rw [𝒲.rn.F_eq]; exact 𝒲.rn.β_eq
      Lω := by rw [𝒲.rn.F_eq]; exact 𝒲.rn.omega_le }
  obtain ⟨a₀, ha₀⟩ : ∃ a₀, a₀ = Φ.c.fR / 2 * Φ.c.α₀ (n + 1) := ⟨_, rfl⟩
  obtain ⟨a₁, ha₁⟩ : ∃ a₁, a₁ = Φ.c.fR / 2 * Φ.c.α₁ (n + 1) := ⟨_, rfl⟩
  obtain ⟨hrs, hsp, H⟩ := 𝒲.rn.hasNums X₁ hk hfit (a₀ := a₀) (a₁ := a₁) (by rw [ha₀, 𝒲.rn.fR_eq, 𝒲.rn.α₀_eq _ hk]) (by rw [ha₁, 𝒲.rn.fR_eq, 𝒲.rn.α₁_eq _ hk])
  rw [𝒲.rn.Br_eq] at hsp H
  rw [𝒲.rn.F_eq, 𝒲.rn.κp_eq, 𝒲.rn.c₁₂_eq, 𝒲.rn.C₁₉_eq] at H
  obtain ⟨hΛ, old, hR, holdT, hside, hΛK⟩ := 𝒲.exists_oldRTerms hk h
  obtain ⟨hA, hJ, H⟩ := H hΛ (m := createdMoves C.L ((C.L : ℝ) ^ C.eM) Φ.Q₀.Br a₀ a₁ (𝒲.rn.K.c * (Φ.s.α₀ n / 𝒲.rn.K.f)) (Φ.oldWeight n)) rfl
  obtain ⟨Ns, hNs, hNs', hdep⟩ := 𝒲.rn.depth_le n hk
  obtain ⟨nums, hα, hb₀, hb₁, hκr, hbd⟩ := H (T := old.T) (ϱ := fun j => Φ.c.ϱ j) hNs hNs' (fun i hi => hdep i.1 (Nat.lt_succ_iff.1 i.1.2) ((holdT i).1 hi).2.2.1 ((holdT i).1 hi).2.2.2) hΛK
    (fun j => 𝒲.classes.ϱ_nonneg j) fun i hi => (𝒲.rn.ϱ_eq i.1 ((Nat.lt_succ_iff.1 i.1.2).trans hk.le) ((holdT i).1 hi).2.2.1).le
  -- the source
  have hsrc : X₁.StepSource O (3 / 5 * ((𝒲.𝔫.withThreshold (5 / 3 * Φ.s.ϑ n)).εf / 𝒞₁.g)) (𝒲.rn.K.CB * (5 / 3 * (3 / 5 * ((𝒲.𝔫.withThreshold (5 / 3 * Φ.s.ϑ n)).εf / 𝒞₁.g)) * |𝒞₁.g|)) 𝒲.F.cE := by
    obtain ⟨m₁, R₁, CS, δ₀, hsz⟩ := 𝒲.rn.sizes
    rw [𝒲.rn.CB_eq]
    exact (FluctStep.exists_stepSource G Φ.c.hG G.isClosed_mats 𝒲.R₀ 𝒲.rn.h28 𝒲.𝔫.rM 𝒲.rn.rM_pos).choose_spec.choose_spec.choose_spec.2.2.2 X₁ O rfl
      (hsz 𝒯.geo.S n 𝒲.L_eq rfl 𝒯.geo.step.lt_k 𝒲.R27 𝒲.wide 𝒯.geo.torus X₁.hmw X₁.hC) 𝒲.R27 𝒲.rn.C₁₉_nonneg 𝒲.rn.source_c (𝒲.rn.ccube_le.trans (by norm_num)) 𝒲.rn.RW_le 𝒲.rn.γ_pos
      𝒲.rn.β_eq.ge 𝒲.rn.cGam_le le_rfl nums.t_pos (hrs.trans 𝒲.rn.rs_eq.le)
  -- the grids
  have hgrid : StepMap.GridNums X₁ 𝒲.F 𝒲.𝔫.γ 𝒲.rn.C₁₉ G.isClosed_mats 𝒲.good :=
    { ϱ_le := by
        change Φ.Q₀.P.ϱ ≤ Φ.Q₀.layer.ϱb
        rw [hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, 𝒲.numbers.layer_eq]
        exact 𝒲.ϱ_le
      mc_le := by
        change 2 * (27 + C.L) * C.L ^ Φ.Q₀.mc ≤ C.L ^ C.eM
        rw [𝒲.numbers.mc_eq]
        exact 𝒲.block_le
      radii := fun Br b₀ b₁ _ hr => by
        have h1 : 6 * b₀ ≤ C.L * Φ.c.ᾱ₀ := hLr ▸ hr.six
        have h2 : 2 * b₁ ≤ C.L * Φ.c.ᾱ₁ := hLr ▸ hr.two
        have h3 := hr.pos₀
        have h4 := hr.pos₁
        have hL0 : (0 : ℝ) < C.L := by linarith only [hL1]
        constructor
        · refine le_trans ?_ 𝒲.rn.rep_le₀
          calc (C.L : ℝ) ^ 2 * b₀ ≤ (C.L : ℝ) ^ 2 * (C.L * Φ.c.ᾱ₀) := mul_le_mul_of_nonneg_left (by linarith only [h1, h3]) (by positivity)
            _ = (C.L : ℝ) ^ 3 * Φ.c.ᾱ₀ := by ring
        · refine le_trans ?_ 𝒲.rn.rep_le₁
          calc (C.L : ℝ) * b₁ ≤ (C.L : ℝ) * (C.L * Φ.c.ᾱ₁) := mul_le_mul_of_nonneg_left (by linarith only [h2, h4]) hL0.le
            _ = (C.L : ℝ) ^ 2 * Φ.c.ᾱ₁ := by ring
      RW_ge := 𝒲.rn.RW_ge
      RWM := 𝒲.rn.RWM
      γ_nonneg := 𝒲.rn.γ_pos.le
      ccube_le := 𝒲.rn.ccube_le
      C₁₉_nonneg := 𝒲.rn.C₁₉_nonneg }
  have hspace : X₁.SpaceRadii Φ.Q₀.Br Φ.c.ᾱ₀ Φ.c.ᾱ₁ :=
    { pos₀ := hα₀
      pos₁ := hα₁
      sum := 𝒲.rn.space_sum
      seven := by rw [hLr]; exact mul_le_mul_of_nonneg_right (by linarith only [hL1]) hα₀.le
      three := by rw [hLr]; exact mul_le_mul_of_nonneg_right (by linarith only [hL1]) hα₁.le
      five := by rw [hLr]; exact 𝒲.rn.space_five }
  have ha₀0 : 0 ≤ a₀ := hsp.pos₀.le
  have hrad : (FluctStep.createdInput (F := 𝒲.F) (m := createdMoves C.L ((C.L : ℝ) ^ C.eM) Φ.Q₀.Br a₀ a₁ (𝒲.rn.K.c * (Φ.s.α₀ n / 𝒲.rn.K.f)) (Φ.oldWeight n)) old hsrc nums).RadiiLe Φ.Q₀.Br (2 * a₀) (2 * a₁) :=
    FluctStep.CreatedInput.radiiLe_of (M := 1) rfl ha₀0 hα hb₀.ge hb₁.ge
  have hbd' : 1 / 2 * Φ.s.ĝ (n + 1) ^ 𝒲.rn.K.κ₀ = Φ.c.ϱ (n + 1) / 2 := by
    rw [𝒲.rn.ϱ_eq (n + 1) hk (Nat.le_add_left 1 n)]
    ring
  subst ha₀ ha₁
  exact ⟨{
    toTorus := 𝒯, trivial := htriv, isTorus := htor, ε₁_eq := hε, ΩD_eq := hΩD, stepTheorem₀ := hstep, gainTheorem₀ := hgain, selfReps := hself
    𝒞₀ := 𝒞.weaken 𝒲.E₀_pos hE
    𝒞₁ := 𝒞₁
    g₀ := hg
    g₁ := hg₁'
    β₀ := fun j _ _ => hβ j
    β₁ := fun j _ _ => hβ₁ j
    T₀ := fun j h1 h2 => (congrArg OldFamily.E (hT j)).trans (hTE j h1 h2)
    T₁ := hT₁
    full₀ := hfull
    args₁ := hargs
    over₁ := hover
    set₁ := hset
    X₀ := X₀
    X₁ := X₁
    cut₀ := hcut
    cut₁ := hcut₁
    cut_same := fun b b' => funext fun s => (hcut₁ b s).trans (hcut₁ b' s).symm
    terms₀ := hrate
    Tg := Tg
    Tg_eq := hTg
    obj := O, mv := createdMoves C.L ((C.L : ℝ) ^ C.eM) Φ.Q₀.Br _ _ (𝒲.rn.K.c * (Φ.s.α₀ n / 𝒲.rn.K.f)) (Φ.oldWeight n), mv_eq := rfl, Bb := _, cΓ := _, tb := _
    tb_eq := rfl, Bb_eq := rfl, cΓ_eq := rfl, rs_le := hrs
    old := old, old_R := hR, old_T := holdT, source := hsrc, nums := nums, grid := hgrid
    walks := fun D' => (StepGrid.exists_walksCorr Φ.c.hG G.isClosed_mats 𝒲.connected 𝒲.R₀ 𝒲.rn.h28 𝒲.P₀ 𝒲.𝔫.rM 𝒲.F.β 𝒲.F.β_pos 𝒲.F.β_lt 𝒲.F.RW 𝒲.F.hRW).choose_spec.choose_spec.choose_spec.2 rfl rfl
      𝒲.L_eq 𝒲.L_eq 𝒲.R27 𝒲.R27 𝒲.rn.RWM 𝒲.rn.walk_mw 𝒲.rn.e_eq 𝒲.rn.walk_low 𝒲.rn.RX_ge 𝒲.rn.RW_ne 𝒲.rn.γ_pos 𝒲.rn.walk_c D'
    old_side := hside.dvd
    spaces_old := hspace
    spaces_new := hsp
    sets := 𝒲.rn.sets n hk
    radii := hrad
    exp_tA := hA
    lt_tJ := hJ
    b₀_eq := hb₀.trans (by ring)
    b₁_eq := hb₁.trans (by ring)
    κr_eq := hκr
    bound_le := hbd.trans hbd'.le }⟩

end CoreLean.WilsonLoop

end
