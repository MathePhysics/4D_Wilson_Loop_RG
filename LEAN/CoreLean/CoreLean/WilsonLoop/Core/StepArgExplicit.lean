module

public import CoreLean.WilsonLoop.Core.StepArgAdmissible
public import CoreLean.WilsonLoop.Core.DeepPairs
public import CoreLean.BGA2
public import CoreLean.AA2b
public import CoreLean.DomainSum

@[expose] public section

/-!
# The explicit conditions give the bounds of a step's argument

Core, `cor:step-argument-admissible` and `cor:support-argument-admissible`: the pair is given on a set `Z` with the conditions (E1), (E3), (E4), and its gauge field is
regular on a margin about the sets on which the step forms its fields. The conditions on the forms are used in `Z` only.

* `inLayer_sc`: a site lies in the layer of its index for the sequence of the step.
* `IsRegularIn`: the plaquettes and the currents of a gauge field on a set are bounded in the units of the layers.
* `SitesIn`: the sites of a set and the boxes of two sites in it lie in a second set; the points between the sites do not matter.
* `IsStepArg.of_explicit`: `ExplicitConditions` on `Z`, with a form which vanishes at the other bonds, and the regularity of the gauge field on `Yt` give `IsStepArg` on `Yt`
  and on `Ys ⊂ Z`, with `n' = 2 max d_iρ_{1,i}` and `γ₀ = max d_iρ_{0,i}/C_J`.
-/

open Set

open scoped Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators WalkLocal RetainedGauge RetainedUnit RetainedVariational RetainedSmallField WalkFamilies LatticePaths MovedPlaquette SpaceStability

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {S : SeqDom}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **A site lies in the layer of its index** for the sequence of the step, whose domains above the scale `j` are empty. -/
theorem inLayer_sc {j : ℕ} (hemp : ∀ i, j < i → S.Ω i = ∅) (x : Site (SequenceAverages.N0 S)) : InLayer S S.Ω j (S.toDomSeq.sc x) x where
  le := by
    by_contra h
    have h1 := S.mem_toDomSeq_Ω.mp (S.toDomSeq.mem_sc x)
    rw [hemp _ (not_le.1 h)] at h1
    exact h1
  mem := S.mem_toDomSeq_Ω.mp (S.toDomSeq.mem_sc x)
  notMem _ hx := S.toDomSeq.not_mem_sc_succ x (S.mem_toDomSeq_Ω.mpr hx)

/-- **The gauge field is regular on the set `Z`** in the units of the layers of the sequence `Ω`, with the constants `τ_l`: the plaquettes of `Z` and the currents at the interior
bonds of `Z` are bounded in the unit of every domain `Ω_l`, `l ≤ j`, which contains their first site. -/
structure IsRegularIn (hG : G.LieInput) (S : SeqDom) (τ : ℕ → ℝ) (j : ℕ) (Ω : ℕ → Set (Tor (ellT S.L S.mT))) (Z : Set (Tor (ellT S.L S.mT)))
    (U : Config N (SequenceAverages.N0 S)) : Prop where
  plaq : ∀ l ≤ j, ∀ μ ν x, μ ≠ ν → S.ef x ∈ Ω l → PlaqIn (RetainedSmallField.fineSet S Z) μ ν x →
    hs ((CoreLean.plaq U μ ν x : Mat) - 1) ≤ τ l * (SequenceAverages.a0 S / sp S.L S.k l) ^ 2
  current : ∀ l ≤ j, ∀ μ x, S.ef x ∈ Ω l → IsInteriorBond S (RetainedSmallField.fineSet S Z) μ x → sp S.L S.k l ^ 3 * ‖CoreLean.current (PairConcrete.aC S) hG U μ x‖ ≤ τ l

omit [NeZero N] in
/-- The bounds hold on smaller sets, at lower scales, and for smaller domains. -/
theorem IsRegularIn.mono {τ : ℕ → ℝ} {j j' : ℕ} {Ω Ω' : ℕ → Set (Tor (ellT S.L S.mT))} {Z Z' : Set (Tor (ellT S.L S.mT))} {U : Config N (SequenceAverages.N0 S)}
    (h : IsRegularIn hG S τ j Ω Z U) (hj : j' ≤ j) (hΩ : ∀ l ≤ j', Ω' l ⊆ Ω l) (hZ : Z' ⊆ Z) : IsRegularIn hG S τ j' Ω' Z' U :=
  ⟨fun l hl μ ν x hμ hx hP => h.plaq l (hl.trans hj) μ ν x hμ (hΩ l hl hx) (RetainedSmallField.plaqIn_mono S (preimage_mono hZ) hP),
    fun l hl μ x hx hI => h.current l (hl.trans hj) μ x (hΩ l hl hx) (WalkFamilies.isInteriorBond_mono (preimage_mono hZ) hI)⟩

/-- **The sites of `A` and the boxes of two sites in `A` lie in `Z`.** The bounds of an argument on a set `A` of the torus read these only; for a set of cubes cut to the sites of a support
the points between the sites are not controlled. -/
structure SitesIn (S : SeqDom) (A Z : Set (Tor (ellT S.L S.mT))) : Prop where
  site : RetainedSmallField.fineSet S A ⊆ RetainedSmallField.fineSet S Z
  box : ∀ (O : Finset (Fin 4 → ℤ)) (hO : O.Nonempty) (x x' : Site (SequenceAverages.N0 S)), pairBox S O hO x x' ⊆ A → pairBox S O hO x x' ⊆ Z

theorem SitesIn.of_subset {A Z : Set (Tor (ellT S.L S.mT))} (h : A ⊆ Z) : SitesIn S A Z := ⟨fun _ hx => h hx, fun _ _ _ _ hb => hb.trans h⟩

omit [NeZero N] in
/-- **`ExplicitConditions` give the bounds of a step's argument** (see the module documentation). -/
theorem IsStepArg.of_explicit {βd CJ t ν₁ γ₀ : ℝ} {j : ℕ} {Z Yt Ys : Set (Tor (ellT S.L S.mT))} {d ρ₀ ρ₁ τ : ℕ → ℝ} {Ω : ℕ → Set (Tor (ellT S.L S.mT))}
    {Ub U : Config N (SequenceAverages.N0 S)} {J A' p : Form1 N (SequenceAverages.N0 S)} {K : Form2 N (SequenceAverages.N0 S)} {ψ : Form0 N (SequenceAverages.N0 S)}
    (h : ExplicitConditions S G βd Ω j Z d ρ₀ ρ₁ CJ Ub J U A' K ψ p) (hA : ∀ μ x, x ∉ bondsOf (RetainedSmallField.fineSet S Z) μ → A' μ x = 0)
    (hlay : ∀ x ∈ RetainedSmallField.fineSet S (Z ∪ Yt), InLayer S Ω j (S.toDomSeq.sc x) x) (hreg : IsRegularIn hG S τ j Ω Yt U)
    (ht : ∀ i ≤ j, τ i ≤ t) (hν : ∀ i ≤ j, d i * ρ₁ i ≤ ν₁) (hγ₀ : 0 ≤ γ₀) (hγ : ∀ i ≤ j, d i * (ρ₀ i / CJ) ≤ γ₀) (hYs : SitesIn S Ys Z) (hν₁ : 0 ≤ ν₁) :
    IsStepArg hG S Yt Ys βd t (2 * ν₁) γ₀ U A' K ψ p where
  plaq μ ν x hμ hx := by
    have hl := hlay x (Or.inr hx.1)
    rw [vectorBlockSpacing_eq_sp]
    exact (hreg.plaq _ hl.le μ ν x hμ hl.mem hx).trans (mul_le_mul_of_nonneg_right (ht _ hl.le) (sq_nonneg _))
  current μ x hx := by
    have hl := hlay x (Or.inr hx.1.1)
    rw [vectorBlockSpacing_eq_sp]
    exact (hreg.current _ hl.le μ x hl.mem hx).trans (ht _ hl.le)
  vector x hx := by
    have hl := hlay x (Or.inl (hYs.site hx))
    have hs := Lattices.sp_pos (k := S.k) S.Lpos (S.toDomSeq.sc x)
    rw [vectorBlockSpacing_eq_sp]
    have h1 : sp S.L S.k (S.toDomSeq.sc x) * ‖fun μ => A' μ x‖ ≤ ν₁ :=
      (le_div_iff₀' hs).1 ((pi_norm_le_iff_of_nonneg (div_nonneg hν₁ hs.le)).2 fun μ => (le_div_iff₀' hs).2 (by
        by_cases hb : x ∈ bondsOf (RetainedSmallField.fineSet S Z) μ
        · exact (h.form_sup _ x hl μ hb).trans (hν _ hl.le)
        · rw [hA μ x hb, norm_zero, mul_zero]
          exact hν₁))
    refine ⟨h1.trans (by linarith only [hν₁]), fun μ ν hP => ?_⟩
    rw [two_mul]
    exact add_le_add h1 ((h.form_grad _ x hl μ ν (RetainedSmallField.plaqIn_mono S hYs.site hP)).trans (hν _ hl.le))
  second x hx := by
    have hl := hlay x (Or.inl (hYs.site hx))
    have hs := Lattices.sp_pos (k := S.k) S.Lpos (S.toDomSeq.sc x)
    have h2 : 0 ≤ γ₀ / sp S.L S.k (S.toDomSeq.sc x) ^ 2 := by positivity
    rw [vectorBlockSpacing_eq_sp]
    refine ⟨fun μ ν hμ hP => ?_, ?_, ?_, ?_, fun μ hμ => ?_⟩
    · exact (h.K_sup _ x hl μ ν hμ (RetainedSmallField.plaqIn_mono S hYs.site hP)).trans (hγ _ hl.le)
    · refine (le_div_iff₀' (pow_pos hs 2)).1 ((holderNormOn_le_iff h2).2 fun q y y' Γ hb hy hd hsh => (le_div_iff₀' (pow_pos hs 2)).2 ?_)
      obtain ⟨rfl, h3, h4⟩ := hb
      exact (h.K_holder _ y hl q.1 q.2 y' Γ h3 (hYs.box _ _ _ _ h4) hy hd hsh).trans (hγ _ hl.le)
    · exact (h.ψ_sup _ x hl (hYs.site hx)).trans (hγ _ hl.le)
    · refine (le_div_iff₀' (pow_pos hs 2)).1 ((holderNormOn_le_iff h2).2 fun q y y' Γ hb hy hd hsh => (le_div_iff₀' (pow_pos hs 2)).2 ?_)
      obtain ⟨rfl, h4⟩ := hb
      exact (h.ψ_holder _ y hl y' Γ (hYs.box _ _ _ _ h4) hy hd hsh).trans (hγ _ hl.le)
    · exact (h.p_sup _ x hl μ (WalkFamilies.isInteriorBond_mono hYs.site hμ)).trans (hγ _ hl.le)

/-- **The sites of a union of cubes of `π_n` have their neighbours in its neighbourhood.** -/
theorem plaqIn_tilde {n : ℕ} (hn : n ≤ S.k) (hM : 1 ≤ S.mM) {Y : Set (Tor (ellT S.L S.mT))} (hY : IsCubeUnion S (gridSide S (S.L ^ S.mM) n) Y)
    {x : Site (SequenceAverages.N0 S)} (hx : S.ef x ∈ Y) (μ ν : Fin 4) :
    PlaqIn (RetainedSmallField.fineSet S (tilde S (gridSide S (S.L ^ S.mM) n) Y)) μ ν x := by
  have ha := SequenceAverages.a0_pos S
  have hside : 3 * SequenceAverages.a0 S ≤ gridSide S (S.L ^ S.mM) n := by
    unfold gridSide
    have h1 : (3 : ℝ) ≤ ((S.L ^ S.mM : ℕ) : ℝ) := by exact_mod_cast (S.three_le_L.trans (Nat.le_self_pow (by omega) S.L) : 3 ≤ S.L ^ S.mM)
    have h2 : SequenceAverages.a0 S ≤ sp S.L S.k n := by
      have := S.sp_mono (Nat.zero_le n)
      simpa [sp, SequenceAverages.a0] using this
    exact mul_le_mul h1 h2 ha.le (by positivity)
  have hmem : ∀ y, dist (S.ef y) (S.ef x) ≤ 2 * SequenceAverages.a0 S → S.ef y ∈ tilde S (gridSide S (S.L ^ S.mM) n) Y := fun y hy =>
    mem_tilde_of_near S (gridSide_pos S S.mM n) (Nat.pos_of_ne_zero (NeZero.ne (scaleCells S n))) (by rw [mul_comm]; exact (scale_period S hn).symm) hY hx
      (hy.trans_lt (by linarith only [hside, ha]))
  have e1 : ∀ κ, dist (S.ef (x + unit _ κ)) (S.ef x) ≤ SequenceAverages.a0 S := fun κ => support_neighbor_dist S x κ
  refine ⟨hmem x (by rw [dist_self]; positivity), hmem _ ((e1 μ).trans (by linarith only [ha])), hmem _ ((e1 ν).trans (by linarith only [ha])), hmem _ ?_⟩
  linarith only [dist_triangle (S.ef (x + unit _ μ + unit _ ν)) (S.ef (x + unit _ μ)) (S.ef x), support_neighbor_dist S (x + unit _ μ) ν, e1 μ]

end CoreLean.WilsonLoop

end
