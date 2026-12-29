module

public import CoreLean.WilsonLoop.Core.CreditStep
public import CoreLean.WilsonLoop.Core.StepComponentPieces

/-!
# The factors of the components of a fresh density

Core (`BALABAN_CORE.tex`), the proof of `prop:large-field-factors`, step (3): the bound `eq:large-field-factor` for a density gives the bound for the fresh density which a step forms from it.

* `CoreTerm.stepComp_inl_eq_iff`, `CoreTerm.card_oldIn`: the old components in a component of the new region.
* `StepFrame.HasStepFactorBound`: the bound of the relative factor after a step, `lem:step-relative-factor`, with the numbers of the credits.
* `StepFrame.HasFactorBounds.step`: the induction step.
-/

@[expose] public section

open Finset

open scoped Classical ENNReal

noncomputable section

namespace CoreLean.WilsonLoop

open Cubes CubeGrid Label CoreTerm DensityTerm.ComponentForm HistoryTests

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {Φ : StepFrame C G} {n : ℕ} {hk : n < C.k}

/-- The region of large fields of a label with confined relic regions is a union of cubes of `𝗋_n`. -/
theorem Label.ConfinedRelics.isUnion_r_Z_self {m : ℕ} {ℓ : Label C m} (h : ℓ.ConfinedRelics) : (C.r m ℓ.ord_le).IsUnion (ℓ.Z m) := by
  cases m with
  | zero =>
    intro x hx
    rw [ℓ.Z_zero] at hx
    exact absurd hx (notMem_empty x)
  | succ m => exact h.isUnion_r_Z le_rfl (Nat.le_add_left 1 m)

namespace StepFrame

/-- The factors of the components of equal terms. -/
theorem factor_congr {m : ℕ} {op : ℕ → ROperationParams} {K : StepConsts G} {heM₁ : Φ.c.minimiser.eM₁ ≤ C.mT + C.k} {E₁ β' : ℝ} {t u : FormedTerm C G m} (h : t = u) (X : t.1.label.largeComponents) (hX : X.1 ∈ u.1.label.largeComponents) :
    Φ.factor op K heM₁ E₁ β' t X = Φ.factor op K heM₁ E₁ β' u ⟨X.1, hX⟩ := by
  subst h
  rfl

namespace StepTermData

variable {K : StepConsts G} {D : DensityCouplings N C} {t : FormedTerm C G n} {p : t.1.label.StepTermIndex hk} (d : Φ.StepTermData hk K D t p)

include d in
/-- An old component belongs to the component of the new region in which it lies. -/
theorem stepComp_inl_eq_iff {X : Finset (C.pi (n + 1) hk).Idx} (hX : X ∈ (stepLabel d.T p.region p.R p.newΛ).largeComponents) (Z : t.1.label.largeComponents) :
    stepComp d.T p.region p.R p.newΛ (.inl Z) = X ↔ (C.pi n hk.le).unionSites Z.1 ⊆ (C.pi (n + 1) hk).unionSites X := by
  refine ⟨fun h x hx ↦ ?_, fun h ↦ ?_⟩
  · rw [← h, stepComp_inl d.T hx]
    exact Label.mem_unionSites_compAt (Label.Z_subset_step_Z _ d.T.hLR (Label.unionSites_subset_Z_of_mem_largeComponents Z.2 hx))
  · obtain ⟨c, hc⟩ := Label.nonempty_of_mem_largeComponents Z.2
    have hx : (C.pi n hk.le).centre c ∈ (C.pi n hk.le).unionSites Z.1 := mem_unionSites.2 (by rwa [cubeOf_centre])
    rw [stepComp_inl d.T hx]
    exact Label.compAt_eq_of_mem hX (h hx)

/-- The number of the old components in a component of the new region. -/
theorem card_oldIn {ϱ : IndexedDensity C G n hk.le} {i : ϱ.density.Index} {p : (ϱ.formed i).1.label.StepTermIndex hk} (d : Φ.StepTermData hk K D (ϱ.formed i) p) {X : Finset (C.pi (n + 1) hk).Idx}
    (hX : X ∈ (stepLabel d.T p.region p.R p.newΛ).largeComponents) : Fintype.card (OldIn d.T p.region p.R p.newΛ X) = #(ϱ.componentsIn i ((C.pi (n + 1) hk).unionSites X)) := by
  rw [← card_univ]
  refine card_bij (fun Z _ ↦ Z.1.1) (fun Z _ ↦ mem_filter.2 ⟨Z.1.2, (d.stepComp_inl_eq_iff hX Z.1).1 Z.2⟩) (fun Z _ Z' _ h ↦ Subtype.ext (Subtype.ext h)) fun Z hZ ↦ ?_
  obtain ⟨h1, h2⟩ := mem_filter.1 hZ
  exact ⟨⟨⟨Z, h1⟩, (d.stepComp_inl_eq_iff hX ⟨Z, h1⟩).2 h2⟩, mem_univ _, rfl⟩

end StepTermData

variable (Φ) in
/-- **The bound of the relative factor after a step** (Core, `lem:step-relative-factor`), with the numbers of the credits: a failure gains `c_n`, and a cube of the component costs `C_𝖲 ℓ_n^𝖾`. -/
def HasStepFactorBound (op : ℕ → ROperationParams) (K : StepConsts G) (heM₁ : Φ.c.minimiser.eM₁ ≤ C.mT + C.k) (E₁ β' : ℝ) (𝔠 : CreditData) (hk : n < C.k) : Prop :=
  ∀ (D : DensityCouplings N C) (t : FormedTerm C G n) (p : t.1.label.StepTermIndex hk) (d : Φ.StepTermData hk K D t p), t.1.IsDensityTerm Φ.c D Φ.Sp → ∀ (a : ℝ) (X : (stepLabel d.T p.region p.R p.newΛ).largeComponents),
    Φ.factor op K heM₁ E₁ β' (d.formed a) X ≤ (∏ Z : OldIn d.T p.region p.R p.newΛ X.1, Φ.factor op K heM₁ E₁ β' t Z.1) *
      ENNReal.ofReal (Real.exp (-(𝔠.gain Φ.s n * d.failures X) + 𝔠.CS * logInv (Φ.s.ĝ n) ^ 𝔠.e * #(compCubes (.ofCascade p.region p.R p.newΛ) d.T.hLR X.1)))

/-- A positive clock belongs to a small component. -/
def Clocks.IsSmallOfPos {hn : n ≤ C.k} {ϱ : IndexedDensity C G n hn} (clk : Clocks ϱ) : Prop :=
  ∀ i X b, clk i X b → 0 < b → C.IsSmallComponent hn (cover (C.pi n hn) (C.r n hn) X)

theorem isSmallOfPos_isFreshClock {K : StepConsts G} {a : ℝ} {ϱ : IndexedDensity C G n hk.le} (clk : Clocks ϱ) (ϱ' : IndexedDensity C G (n + 1) hk) : (Φ.IsFreshClock K a clk ϱ').IsSmallOfPos := by
  rintro i' X b ⟨i, p, d, hX, -, -, h⟩ hb
  split_ifs at h with hc
  · exact hc.2.1
  · exact absurd h hb.ne'

/-- **The factors of the components of a fresh density** (Core, the proof of `prop:large-field-factors`, step (3)). -/
theorem HasFactorBounds.step {op : ℕ → ROperationParams} {K : StepConsts G} {heM₁ : Φ.c.minimiser.eM₁ ≤ C.mT + C.k} {E₁ β' : ℝ} {𝔠 : CreditData} {a : ℝ} {ϱ : IndexedDensity C G n hk.le} {ϱ' : IndexedDensity C G (n + 1) hk} {clk : Clocks ϱ}
    (h : Φ.HasFactorBounds op K heM₁ E₁ β' 𝔠 ϱ clk) (H : Φ.IsStepOf hk K a ϱ ϱ') (hden : ∀ i, (ϱ.density.term i).IsDensityTerm Φ.c ϱ.density.couplings Φ.Sp) (hconf : ∀ i, (ϱ.density.term i).label.ConfinedRelics)
    (hc : 𝔠.IsStepBounded C Φ.s op n) (hL : 28 ≤ C.L) (hK : 0 < Φ.K₁) (hK1 : Φ.K₁ ≤ 1) (hϑ : 0 < Φ.s.ϑ n) (hϑc : (Φ.c.ϑ n).toReal = Φ.s.ϑ n) (hfac : Φ.HasStepFactorBound op K heM₁ E₁ β' 𝔠 hk)
    (hN : ∀ i (X : (ϱ.density.term i).label.largeComponents) b, clk i X b → b + 1 ≤ CreditData.maxClock C op n) (hsm : clk.IsSmallOfPos) :
    Φ.HasFactorBounds op K heM₁ E₁ β' 𝔠 ϱ' (Φ.IsFreshClock K a clk ϱ') := by
  intro i' X
  refine ⟨?_, fun b hb ↦ ?_⟩
  · -- there is a clock
    obtain ⟨π, h1, h2, -⟩ := H.exists_index
    obtain ⟨d, hd⟩ := h1 i'
    have hX : X.1 ∈ (stepLabel d.T (π i').2.region (π i').2.R (π i').2.newΛ).largeComponents := by
      have h3 : X.1 ∈ (ϱ'.formed i').1.label.largeComponents := X.2
      rw [hd] at h3
      exact h3
    by_cases hc : d.failures ⟨X.1, hX⟩ = 0 ∧ C.IsSmallComponent hk (cover (C.pi (n + 1) hk) (C.r (n + 1) hk) X.1) ∧ #(ϱ.componentsIn (π i').1 ((C.pi (n + 1) hk).unionSites X.1)) = 1
    · obtain ⟨Z, hZ⟩ := card_pos.1 (hc.2.2.symm ▸ one_pos)
      obtain ⟨b, hb⟩ := (h (π i').1 ⟨Z, (mem_filter.1 hZ).1⟩).1
      exact ⟨b + 1, (π i').1, (π i').2, d, hX, hd, h2 i', by rw [ite_eq_left hc]; exact ⟨Z, hZ, b, hb, rfl⟩⟩
    · exact ⟨0, (π i').1, (π i').2, d, hX, hd, h2 i', by rw [ite_eq_right hc]⟩
  · obtain ⟨i, p, d, hX, hd, -, hb⟩ := hb
    have hcd := d.card_oldIn hX
    -- clocks of the old components in the component
    obtain ⟨bf, hbf, hb'⟩ : ∃ bf : OldIn d.T p.region p.R p.newΛ X.1 → ℕ, (∀ Z, clk i Z.1.1 (bf Z)) ∧
        if d.failures ⟨X.1, hX⟩ = 0 ∧ C.IsSmallComponent hk (compCubes (.ofCascade p.region p.R p.newΛ) d.T.hLR X.1) ∧ Fintype.card (OldIn d.T p.region p.R p.newΛ X.1) = 1 then ∃ Z, b = bf Z + 1 else b = 0 := by
      by_cases hc : d.failures ⟨X.1, hX⟩ = 0 ∧ C.IsSmallComponent hk (cover (C.pi (n + 1) hk) (C.r (n + 1) hk) X.1) ∧ #(ϱ.componentsIn i ((C.pi (n + 1) hk).unionSites X.1)) = 1
      · rw [ite_eq_left hc] at hb
        obtain ⟨Z, hZ, b₁, hb₁, rfl⟩ := hb
        obtain ⟨h1, h2⟩ := mem_filter.1 hZ
        obtain ⟨Z₀, hZ₀⟩ : ∃ Z₀ : OldIn d.T p.region p.R p.newΛ X.1, Z₀.1.1 = Z := ⟨⟨⟨Z, h1⟩, (d.stepComp_inl_eq_iff hX ⟨Z, h1⟩).2 h2⟩, rfl⟩
        refine ⟨fun _ ↦ b₁, fun Z' ↦ ?_, ?_⟩
        · rw [Fintype.card_le_one_iff.1 (hcd.trans hc.2.2).le Z' Z₀, hZ₀]
          exact hb₁
        · rw [ite_eq_left ⟨hc.1, hc.2.1, hcd.trans hc.2.2⟩]
          exact ⟨Z₀, rfl⟩
      · rw [ite_eq_right hc] at hb
        choose bf hbf using fun Z : OldIn d.T p.region p.R p.newΛ X.1 ↦ (h i Z.1).1
        exact ⟨bf, hbf, by rw [ite_eq_right fun h1 ↦ hc ⟨h1.1, h1.2.1, hcd.symm.trans h1.2.2⟩]; exact hb⟩
    have hun := (hconf i).isUnion_r_Z_self
    have key : 𝔠.credit C Φ.s op hk X.1 b + 𝔠.CS * logInv (Φ.s.ĝ n) ^ 𝔠.e * #(compCubes (.ofCascade p.region p.R p.newΛ) d.T.hLR X.1) ≤
        ∑ Z : OldIn d.T p.region p.R p.newΛ X.1, 𝔠.credit C Φ.s op hk.le Z.1.1 (bf Z) + 𝔠.gain Φ.s n * d.failures ⟨X.1, hX⟩ := hc.credit_step_le hk hL (fun Z : OldIn d.T p.region p.R p.newΛ X.1 ↦ cover (C.pi n hk.le) (C.r n hk.le) Z.1.1) (fun Z ↦ (isTouchConn_of_mem_touchComponents Z.1.2).cover (C.pi_side_dvd_r hk.le)) bf
      (fun Z hZ ↦ hsm i _ _ (hbf Z) hZ) (fun Z ↦ hN i Z.1 _ (hbf Z)) (compCubes (.ofCascade p.region p.R p.newΛ) d.T.hLR X.1) (d.failures ⟨X.1, hX⟩) b
      (d.boxCount_compCubes_le hK hK1 hϑ hϑc hun ⟨X.1, hX⟩) (fun hf ↦ by
        obtain ⟨h1, h2⟩ := d.compCubes_eq_of_failures_eq_zero hK hK1 hϑ hϑc hun ⟨X.1, hX⟩ hf
        exact ⟨h1, fun Z hZ ↦ ⟨(h2 Z hZ).1, fun h3 ↦ ((h2 Z hZ).2 h3).1⟩⟩) hb'
    have hfo := hfac ϱ.density.couplings (ϱ.formed i) p d (hden i) a ⟨X.1, hX⟩
    refine ((factor_congr hd X hX).trans_le hfo).trans ?_
    have hle : ∀ Z : OldIn d.T p.region p.R p.newΛ X.1, Φ.factor op K heM₁ E₁ β' (ϱ.formed i) Z.1 ≤ ENNReal.ofReal (Real.exp (-𝔠.credit C Φ.s op hk.le Z.1.1 (bf Z))) := fun Z ↦ (h i Z.1).2 _ (hbf Z)
    have hexp : ∏ Z : OldIn d.T p.region p.R p.newΛ X.1, ENNReal.ofReal (Real.exp (-𝔠.credit C Φ.s op hk.le Z.1.1 (bf Z))) =
        ENNReal.ofReal (Real.exp (-∑ Z : OldIn d.T p.region p.R p.newΛ X.1, 𝔠.credit C Φ.s op hk.le Z.1.1 (bf Z))) := by
      rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ (Real.exp_pos _).le, ← Real.exp_sum, sum_neg_distrib]
    have hprod := (Finset.prod_le_prod fun Z (_ : Z ∈ univ) ↦ hle Z).trans_eq hexp
    refine (mul_le_mul' hprod le_rfl).trans ?_
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    have hfin : -(∑ Z : OldIn d.T p.region p.R p.newΛ X.1, 𝔠.credit C Φ.s op hk.le Z.1.1 (bf Z)) + (-(𝔠.gain Φ.s n * d.failures ⟨X.1, hX⟩) + 𝔠.CS * logInv (Φ.s.ĝ n) ^ 𝔠.e * #(compCubes (.ofCascade p.region p.R p.newΛ) d.T.hLR X.1)) ≤
        -𝔠.credit C Φ.s op hk X.1 b := by linarith only [key]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 hfin)

end StepFrame

end CoreLean.WilsonLoop

end
