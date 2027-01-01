module

public import CoreLean.CubeChartBase
public import CoreLean.WilsonLoop.Core.CriticalBase
public import CoreLean.WilsonLoop.Core.CubeSystemNumbers
public import CoreLean.WilsonLoop.Core.PairBase
public import CoreLean.WilsonLoop.Core.StepDensity
public import CoreLean.WilsonLoop.Lattice.GFieldConfig

/-!
# The real bases of critical roots

Core, `lem:layer-base`, `def:evaluation-pairs`(i). Use the shorter sequence for the
minimiser and the zero form for every localised setting of the root.
-/

@[expose] public section

open Set

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices RetainedVariational RetainedSmallField

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
  [ConnectedSpace G.carrier] {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L}
  {hr : G.IsLogRadius r} {hG : G.LieInput} {Kd : BackgroundFieldNumbers}

/-- **A critical field is its own base on its support** (Core, `lem:layer-base`).
The two smallness conditions concern the plaquette bound and the regularity
constant of the data. The form is zero for every exponent. -/
theorem HasSupportMovedMinimiser.exists_isFormedBase_of_isLayerCritical
    (hS : HasSupportMovedMinimiser K hr hG Kd) (hK : K.IsMinimalOrbit hr hG) (hL : 3 ≤ L) :
    ∃ c C ϱ : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ {nb : BaseNumbers}, nb.Kd = Kd →
      nb.ε ≤ c → 0 ≤ nb.η → ∀ {a : ℝ}, 0 ≤ a → a ≤ c →
      2 * ((L : ℝ) ^ 2 * a) ≤ nb.ε → C * a ≤ nb.τ →
      ∀ {S : Scales}, 2 ≤ S.mT → ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R]
      {D : DomainSeq S e he R}, K.Fits D → ϱ ≤ ((R * S.L ^ e : ℕ) : ℝ) → nb.ϱ ≤ ((R * S.L ^ e : ℕ) : ℝ) →
      L * K.R₂ * K.M₁ ≤ S.L ^ e → 27 ≤ R → ∀ {heM₁ : K.eM₁ ≤ S.mT + S.k}
      (T : D.Support K.eM₁ heM₁ K.R₂) {α : ℕ → ℝ} {n : ℕ} {U : Config N S.size},
      IsLayerCritical hG D.toSeqDom α n (Site.cast D.size_eq_N0 '' (T.sites : Set (Site S.size)))
        (U.cast D.size_eq_N0) → (∀ l ≤ n, α l ≤ a) →
      K.IsFormedBase hr hG nb S n D.Ω T.sites U U := by
  obtain ⟨c₀, ϱ, hc₀, hreal⟩ := MinimiserConstants.IsMinimiserBase.real hS hK
  obtain ⟨c₁, hc₁, hmin⟩ := hK.exists_axialMinimiser_of_isLayerCritical hL
  obtain ⟨c₂, C, hc₂, hC, hform⟩ := exists_isBaseRep_of_isLayerCritical hG hL
  refine ⟨min c₀ (min c₁ c₂), C, ϱ, lt_min hc₀ (lt_min hc₁ hc₂), hC, ?_⟩
  intro nb hKd hε hη a ha hac hdata hτ S hm e he R _ D hD hsize hϱ hM hR heM₁ T α n U h hα
  have hac' := hac.trans (min_le_right _ _)
  refine ⟨?_, 0, fun 𝔖 hX hY ↦
    (hform hD.L_eq hD.four_mul_L_le h ha (hac'.trans (min_le_right _ _)) hα
      𝔖 hX hY nb.βd).mono hτ⟩
  let V := GField.ofConfig U ((LatticeKappa.isGField_cast D.size_eq_N0).mp h.real)
  obtain ⟨hfit, ⟨T', ht⟩, hreg, F, u, hF, hU⟩ :=
    hmin hD T (U := V) h ha (hac'.trans (min_le_left _ _)) hα
  have hε₀ : 0 ≤ nb.ε := le_trans (by positivity) hdata
  rw [← ht] at hreg hF hU
  have H := hreal hm hfit hsize hM hR T' hε₀ (hε.trans (min_le_left _ _))
    (hreg.mono hdata) hF u n
  have H' := (H.congr hU hU).mono (j' := n) (Λ' := D.Ω) hη le_rfl
    (fun l hl ↦ (DomainSeq.truncate_Ω_of_le hl).ge) ht.ge
  rw [hKd]
  obtain ⟨e', he', R', hR', D', hi, W, Z, V', g, v, ⟨hf, hR'', hM', hs⟩, rest⟩ := H'
  exact ⟨e', he', R', hR', D', hi, W, Z, V', g, v, ⟨hf, hR'', hM', hϱ.trans hs⟩, rest⟩

/-- **A base on a support containing all the sites of a critical root**
(Core, `lem:layer-base`, `def:evaluation-pairs`(i)). The root can have an arbitrary
region. At positive order the support also contains the entire first domain. A root of the second kind,
which is a base over itself by definition, is one on its own region only. -/
theorem HasSupportMovedMinimiser.exists_holds_on_support_of_mem_criticalRoots
    (hS : HasSupportMovedMinimiser K hr hG Kd) (hK : K.IsMinimalOrbit hr hG) (hL : 3 ≤ L) :
    ∃ c B ϱ : ℝ, 0 < c ∧ 0 ≤ B ∧ ∀ {nb : BaseNumbers}, nb.Kd = Kd →
      nb.ε ≤ c → 0 ≤ nb.η → ∀ {a : ℝ}, 0 ≤ a → a ≤ c →
      2 * ((L : ℝ) ^ 2 * a) ≤ nb.ε → B * a ≤ nb.τ →
      ∀ {C : CubeSystem}, C.L = L → ϱ ≤ ((27 * C.L ^ C.eM : ℕ) : ℝ) → nb.ϱ ≤ ((27 * C.L ^ C.eM : ℕ) : ℝ) →
      L * K.R₂ * K.M₁ ≤ C.L ^ C.eM → ∀ {R : ℕ} [NeZero R]
      (D₀ : DomainSeq C.toScales C.eM C.eM_le_mT R) {α : ℕ → ℝ} {Kreg : ℝ} {reg : ℕ → ℝ}
      (q : Root D₀.toSeqDom N), q ∈ criticalRoots hG D₀.toSeqDom α (rootBases K hr hG nb Kreg reg D₀) →
      (q.P.U ≠ 1 → ∀ l ≤ q.P.j, α l ≤ a) →
      (rootBases K hr hG nb Kreg reg D₀).holds q.P.j q.P.Ω q.P.X q.P.U q.P.U ∨
      ∃ Z : Finset (Site C.size), (∀ x, C.toScales.emb x ∈ q.P.X → x ∈ Z) ∧
        (q.P.U = 1 → Z = Finset.univ) ∧ (1 ≤ q.P.j → q.P.Ω 1 ⊆ C.toScales.toTorus Z) ∧
        (rootBases K hr hG nb Kreg reg D₀).holds q.P.j q.P.Ω (C.toScales.toTorus Z) q.P.U q.P.U := by
  obtain ⟨c, B, ϱ, hc, hB, hbase⟩ := hS.exists_isFormedBase_of_isLayerCritical hK hL
  refine ⟨c, B, ϱ, hc, hB, ?_⟩
  intro nb hKd hε hη a ha hac hdata hτ C hCL hsize hϱ hM R _ D₀ α Kreg reg q hq hbound
  obtain ⟨n, Ω, X, U, rfl, -, -, hq⟩ := hq
  dsimp only [selfRoot] at hbound ⊢
  rcases or_left_comm.1 hq with ⟨-, h, -⟩ | hq
  · exact Or.inl h
  refine Or.inr ?_
  have hm : K.R₂ * K.M₁ ≤ C.L ^ C.eM := by
    rw [mul_assoc] at hM
    exact (Nat.le_mul_of_pos_left _ K.L_pos).trans hM
  have hfit (D : DomainSeq C.toScales C.eM C.eM_le_mT 27) : K.Fits D :=
    MinimiserConstants.fits_of_le hCL C.eM_le_mT hm (by decide) le_rfl D
  have hn : n ≤ C.k := by
    rcases hq with h | ⟨_, _, _, _, _, _, _, _, _, _, _, _, h, _⟩
    · exact h.1
    · exact h.le
  -- Use the full torus for the trivial field, irrespective of the label.
  by_cases hU : U = 1
  · subst U
    let D := DomainSeq.torus C.toScales C.eM C.eM_le_mT 27 n hn
    have hd := hfit D
    have hi : K.eM₁ ≤ C.mT + C.k :=
      hd.eM₁_le.trans (C.eM_le_mT.trans (Nat.le_add_right _ _))
    let T := DomainSeq.Support.univ D K.eM₁ hi K.R₂
    refine ⟨Finset.univ, fun _ _ ↦ Finset.mem_univ _, fun _ ↦ rfl, ?_,
      D.Ω, Finset.univ, fun l hl ↦ Set.inter_subset_left.trans ?_, Subset.rfl, ?_⟩
    · intro _
      rw [Scales.toTorus_univ]
      exact subset_univ _
    · change Ω l ⊆ C.toScales.toTorus (if l ≤ n then Finset.univ else ∅)
      rw [ite_eq_left hl, Scales.toTorus_univ]
      exact subset_univ _
    · rw [Config.cast_one]
      refine hbase hKd hε hη ha hac hdata hτ C.two_le_mT hd hsize hϱ hM le_rfl T
        (α := fun _ ↦ 0) ?_ (fun _ _ ↦ ha) |>.1
      rw [Config.cast_one]
      refine ⟨hn, T.supportCollar hd.two_le_R₂_mul, fun _ _ ↦ G.carrier.one_mem,
        fun l _ μ ν x _ ↦ ?_, baseOne_critical _ _ _⟩
      rw [plaq_one, Units.val_one, sub_self, SupportCont.hs_zero, zero_mul]
  have hα := hbound hU
  rcases hq with h | ⟨R', hR', Ω', h0, h1, h2, h3, h4, -, hΩ, W, hs, hcrit, hX⟩
  · exact (hU h.2).elim
  obtain ⟨rfl, D, Z, rfl, rfl, hwide⟩ := hs
  have hd := hfit D
  have hi : K.eM₁ ≤ C.mT + C.k :=
    hd.eM₁_le.trans (C.eM_le_mT.trans (Nat.le_add_right _ _))
  have hwidth : K.R₂ * C.L ^ K.eM₁ * C.L ≤ C.L ^ (C.eM + 1) := by
    rw [pow_succ]
    exact Nat.mul_le_mul_right _ (by simpa only [MinimiserConstants.M₁_def, hCL] using hm)
  obtain ⟨T, ht⟩ := hwide K.eM₁ K.R₂ hi (hd.eM₁_le.trans (Nat.le_succ _)) hwidth
  refine ⟨T.sites, ?_, fun heq ↦ (hU heq).elim, ?_, D.Ω, T.sites,
    fun l hl ↦ Set.inter_subset_left.trans (hΩ l hl), Subset.rfl, ?_⟩
  · intro y hy
    rw [ht]
    have hy' : D₀.toSeqDom.ef (y.cast D₀.size_eq_N0) ∈ X := by
      rwa [D₀.ef_eq_emb, Site.cast_symm_cast]
    exact Site.cast_mem_image_cast.1 (hX _ hy')
  · exact fun h₁ ↦ (hΩ 1 h₁).trans (Scales.toTorus_mono T.Ω_one_subset)
  · refine hbase hKd hε hη ha hac hdata hτ C.two_le_mT hd hsize hϱ hM le_rfl T ?_ hα |>.1
    rw [ht, Config.cast_cast]
    exact hcrit

/-- **A critical root is its own base on the domain of the term**
(Core, `def:evaluation-pairs`(i), `lem:layer-base`). For a nontrivial field the
term domain is a union of fine cells. This converts the inclusion of its sites
in `criticalRoots` into the inclusion of regions required by `rootBases`.
It also suffices at positive order that the region lies in the first domain.
The trivial field works on any region, without a condition on the layer constants. -/
theorem HasSupportMovedMinimiser.exists_holds_of_mem_criticalRoots
    (hS : HasSupportMovedMinimiser K hr hG Kd) (hK : K.IsMinimalOrbit hr hG) (hL : 3 ≤ L) :
    ∃ c B ϱ : ℝ, 0 < c ∧ 0 ≤ B ∧ ∀ {nb : BaseNumbers}, nb.Kd = Kd →
      nb.ε ≤ c → 0 ≤ nb.η → ∀ {a : ℝ}, 0 ≤ a → a ≤ c →
      2 * ((L : ℝ) ^ 2 * a) ≤ nb.ε → B * a ≤ nb.τ →
      ∀ {C : CubeSystem}, C.L = L → ϱ ≤ ((27 * C.L ^ C.eM : ℕ) : ℝ) → nb.ϱ ≤ ((27 * C.L ^ C.eM : ℕ) : ℝ) →
      L * K.R₂ * K.M₁ ≤ C.L ^ C.eM → ∀ {R : ℕ} [NeZero R]
      (D₀ : DomainSeq C.toScales C.eM C.eM_le_mT R) {α : ℕ → ℝ} {Kreg : ℝ} {reg : ℕ → ℝ}
      (q : Root D₀.toSeqDom N), q ∈ criticalRoots hG D₀.toSeqDom α (rootBases K hr hG nb Kreg reg D₀) →
      (q.P.U ≠ 1 → (∀ l ≤ q.P.j, α l ≤ a) ∧
        ((∃ X : Finset (Site C.size), q.P.X = C.toScales.toTorus X) ∨
          (1 ≤ q.P.j ∧ q.P.X ⊆ q.P.Ω 1))) →
      (rootBases K hr hG nb Kreg reg D₀).holds q.P.j q.P.Ω q.P.X q.P.U q.P.U := by
  obtain ⟨c, B, ϱ, hc, hB, H⟩ := hS.exists_holds_on_support_of_mem_criticalRoots hK hL
  refine ⟨c, B, ϱ, hc, hB, ?_⟩
  intro nb hKd hε hη a ha hac hdata hτ C hCL hsize hϱ hM R _ D₀ α Kreg reg q hq hterm
  obtain h | ⟨Z, hz, h1, hΩ, hb⟩ := H hKd hε hη ha hac hdata hτ hCL hsize hϱ hM D₀ q hq
    (fun h ↦ (hterm h).1)
  · exact h
  refine (rootBases K hr hG nb Kreg reg D₀).mono hb le_rfl (fun _ _ ↦ Subset.rfl) ?_
  by_cases hU : q.P.U = 1
  · rw [h1 hU, Scales.toTorus_univ]
    exact subset_univ _
  rcases (hterm hU).2 with ⟨Y, hY⟩ | ⟨hj, hX⟩
  · rw [hY]
    exact Scales.toTorus_mono fun x hx ↦ hz x (hY.symm ▸ Scales.emb_mem_toTorus.2 hx)
  · exact hX.trans (hΩ hj)

end CoreLean.WilsonLoop

end
