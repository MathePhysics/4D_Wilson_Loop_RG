module

public import CoreLean.WilsonLoop.Core.JoinedReal
public import CoreLean.WilsonLoop.Core.TermValueGauge

/-!
# The pieces of a term along the families of the third configuration

Core, `def:term-pieces`(iii), `prop:chain-membership`(iii): the value of a term at the third configuration is holomorphic in the parameters of the pieces, and it is the continuation of the value at the
real pairs, where it does not depend on the frame. The frame is formed by the flow of the collar, is not covariant, and depends on the domains and the parameters; the value does not.

* `StepFrame.IsPieceFamily`: a family from the real pairs to the reading of one third configuration.
* `StepFrame.valuesAgree_of_isPieceFamily`: two readings of one third configuration have the same value.
* `StepFrame.analyticOnNhd_termPieceFunction_of_local`: the value is holomorphic in the parameters. The gauge of a reading exists at every value of the parameters, but it is not a holomorphic function of them; the value does not
  depend on it, so that the holomorphy near a point follows from the reading with one gauge near it.
* `StepFrame.readsTermPiece_of_localFamilies`: the hypotheses of the pieces.
-/

@[expose] public section

open Finset Metric Function Filter
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Cubes Label ParamExp Label.TermPieceChain

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {n : ℕ}

namespace StepFrame

variable (Φ : StepFrame C G) (t : CoreTerm C G n) {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n t.label.ord_le).Idx)} {A : TermPieceChain t.label G P 𝒳} (u : A.TermPiecePoint) (b : A.PieceReading)
  (F : ScaleForms N C.size) (p : t.Pending)

/-- **A family from the real pairs to the reading at the domains `D` and the parameters `s`** (Core, `prop:chain-membership`(iii)). On an open set which contains the segment from `-i` to `i` the terms
read a holomorphic family of configurations, rotations, and boundary fields. At `i` it is the reading. At the real points `x` near `0`, where the parameters are the real ones `pieceParameterLine s x`, it is the transform, by one gauge transformation with values in
`G`, of the third configuration of the real pair `b.member x`, of the rotation `ρ₀ x` of the argument, and of the boundary fields `h₀ x` at this configuration on the bonds in `Y₁`. -/
def IsPieceFamily (Y₁ : Finset (Site C.size)) (ρ₀ : ℝ → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) (h₀ : ℝ → Config N C.size → ScaleForms N C.size) (D : t.label.ChainDomains)
    (s : Fin 3 → (C.pi n t.label.ord_le).Idx → ℂ) : Prop :=
  ∃ (S : Set ℂ) (W : ℂ → Config N C.size) (r : ℂ → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) (h : ℂ → ScaleForms N C.size),
    IsOpen S ∧ (∀ y ∈ Set.Icc (-1 : ℝ) 1, (y : ℂ) * Complex.I ∈ S) ∧ t.ReadsAlong Φ.c Φ.Sp Y₁ S W r h F p ∧
    W Complex.I = (b.read D s).pieceRep (u.pieceThird D s) ∧ r Complex.I = (b.read D s).gauge (u.pieceThird D s) * (b.read D s).inputRotation ∧
    h Complex.I = (b.read D s).boundary (u.pieceThird D s) ∧
    ∀ᶠ x : ℝ in 𝓝 0, (∀ μ y, (b.member x).pieceThird D (pieceParameterLine s x) μ y ∈ G.carrier) ∧ (∀ y, ρ₀ x y ∈ G.carrier) ∧ (∀ i μ y, h x i μ y ∈ G.lie) ∧
      ∃ g : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ y, g y ∈ G.carrier) ∧ W x = ((b.member x).pieceThird D (pieceParameterLine s x)).gauge g ∧ r x = g * ρ₀ x ∧
        ∀ i μ y, (μ, y) ∈ t.readBonds Y₁ i → h x i μ y = Ad (g y) (h₀ x ((b.member x).pieceThird D (pieceParameterLine s x)) i μ y)

variable {Φ t u b F p}

variable {v : A.TermPiecePoint} {b' : A.PieceReading} {L : DensityCouplings N C} {E₀ Ec₀ : ℕ → ℝ} {κ κc : ℝ} {Y₁ : Finset (Site C.size)} {ρ₀ : ℝ → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {h₀ : ℝ → Config N C.size → ScaleForms N C.size}
  {τ : t.label.TermIdx}

/-- **Two readings of one third configuration have the same value** (Core, `def:term-pieces`(iii)), at one point: the value agrees on the real family and hence by continuation. -/
theorem termPieceFunction_eq_of_isPieceFamily (ht : t.IsDensityTerm Φ.c L Φ.Sp)
    (hE : ∀ (j : ℕ) (hj : j ≤ C.k), 1 ≤ j → j ≤ n → (L.E j hj).IsRegular G (Φ.Sp.regularPairs Φ.c j hj) (E₀ j) κ)
    (hEc : ∀ (j : ℕ) (hj : j ≤ C.k), 1 ≤ j → j ≤ n → (L.Ec j hj).IsRegularAlong G (Φ.Sp.derivedOver j hj) (Ec₀ j) κc) (hFG : ∀ i μ x, F i μ x ∈ G.lie) {D D' : t.label.ChainDomains} {s s' : Fin 3 → (C.pi n t.label.ord_le).Idx → ℂ}
    (H : Φ.IsPieceFamily t u b F p Y₁ ρ₀ h₀ D s) (H' : Φ.IsPieceFamily t v b' F p Y₁ ρ₀ h₀ D' s')
    (hx : ∀ᶠ x in 𝓝 (0 : ℝ), (b.member x).pieceThird D (pieceParameterLine s x) = (b'.member x).pieceThird D' (pieceParameterLine s' x)) (hτ : τ ∈ t.action.termIdx t.label) (hY : t.action.readSupport τ ⊆ Y₁) :
    Φ.termPieceFunction t u b L F p τ D s = Φ.termPieceFunction t v b' L F p τ D' s' := by
  obtain ⟨S, W, r, h, hS, hseg, hread, e1, e2, e3, hreal⟩ := H
  obtain ⟨S', W', r', h', hS', hseg', hread', e1', e2', e3', hreal'⟩ := H'
  have h1 : (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
  have h0 : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hnear : ∀ {T : Set ℂ}, IsOpen T → (∀ y ∈ Set.Icc (-1 : ℝ) 1, (y : ℂ) * Complex.I ∈ T) → ∀ᶠ x : ℝ in 𝓝 0, (x : ℂ) ∈ T := fun {T} hT hyT ↦ by
    have h2 : ((0 : ℝ) : ℂ) ∈ T := by
      have h3 := hyT 0 h0
      rwa [Complex.ofReal_zero, zero_mul, ← Complex.ofReal_zero] at h3
    exact Complex.continuous_ofReal.continuousAt.eventually (hT.eventually_mem h2)
  have hV := hread.analyticOnNhd_termValue ht hE hEc hS hτ hY
  have hV' := hread'.analyticOnNhd_termValue ht hE hEc hS' hτ hY
  have hEq : ∀ᶠ x : ℝ in 𝓝 0, (t.action.withPieceRotation (r' x)).termValue L (C.spacing 0 : ℂ) Φ.c.hG (W' x) F p (h' x) τ =
      (t.action.withPieceRotation (r x)).termValue L (C.spacing 0 : ℂ) Φ.c.hG (W x) F p (h x) τ := by
    filter_upwards [hx, hreal, hreal', hnear hS hseg, hnear hS' hseg'] with x hxT ⟨a1, a2, a3, g, g1, g2, g3, g4⟩ ⟨_, _, _, g', g1', g2', g3', g4'⟩ hxS hxS'
    refine hread.termValue_eq_of_gauge ht hE hEc hread' hxS hxS' (fun μ y ↦ ?_) (fun y ↦ ?_) a3 hFG (w := g' * g⁻¹) (fun y ↦ G.carrier.mul_mem (g1' y) (G.carrier.inv_mem (g1 y))) ?_ ?_
      (fun i μ y hy ↦ ?_) hτ hY
    · rw [g2]
      exact G.carrier.mul_mem (G.carrier.mul_mem (g1 _) (a1 μ y)) (G.carrier.inv_mem (g1 _))
    · rw [g3]
      exact G.carrier.mul_mem (g1 y) (a2 y)
    · rw [g2, g2', ← hxT, Config.gauge_gauge, inv_mul_cancel_right]
    · rw [g3, g3', mul_assoc, inv_mul_cancel_left]
    · rw [g4 i μ y hy, g4' i μ y hy, ← hxT, ← Ad_mul, Pi.mul_apply, Pi.inv_apply, inv_mul_cancel_right]
  have key := eq_on_segment
    (f := fun z ↦ (t.action.withPieceRotation (r z)).termValue L (C.spacing 0 : ℂ) Φ.c.hG (W z) F p (h z) τ • (1 : Matrix (Fin N) (Fin N) ℂ))
    (g := fun z ↦ (t.action.withPieceRotation (r' z)).termValue L (C.spacing 0 : ℂ) Φ.c.hG (W' z) F p (h' z) τ • (1 : Matrix (Fin N) (Fin N) ℂ))
    (fun y hy ↦ (hV _ (hseg y hy)).smul analyticAt_const) (fun y hy ↦ (hV' _ (hseg' y hy)).smul analyticAt_const)
    (hEq.mono fun x hx ↦ congrArg (· • (1 : Matrix (Fin N) (Fin N) ℂ)) hx.symm) h1
  rw [Complex.ofReal_one, one_mul] at key
  have key' := smul_left_injective ℂ (one_ne_zero (α := Matrix (Fin N) (Fin N) ℂ)) key
  rw [e1, e2, e3, e1', e2', e3'] at key'
  exact key'

/-- **Two readings of one third configuration have the same value** (Core, `def:term-pieces`(iii): the value agrees on the real family and hence by continuation). -/
theorem valuesAgree_of_isPieceFamily {L : DensityCouplings N C} (ht : t.IsDensityTerm Φ.c L Φ.Sp) {E₀ Ec₀ : ℕ → ℝ} {κ κc : ℝ}
    (hE : ∀ (j : ℕ) (hj : j ≤ C.k), 1 ≤ j → j ≤ n → (L.E j hj).IsRegular G (Φ.Sp.regularPairs Φ.c j hj) (E₀ j) κ)
    (hEc : ∀ (j : ℕ) (hj : j ≤ C.k), 1 ≤ j → j ≤ n → (L.Ec j hj).IsRegularAlong G (Φ.Sp.derivedOver j hj) (Ec₀ j) κc) (hFG : ∀ i μ x, F i μ x ∈ G.lie) {Y₁ : Finset (Site C.size)}
    {ρ₀ : ℝ → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {h₀ : ℝ → Config N C.size → ScaleForms N C.size} {𝒟 : Set t.label.ChainDomains} {R : ℝ}
    (H : ∀ D ∈ 𝒟, ∀ s ∈ ball (0 : Fin 3 → (C.pi n t.label.ord_le).Idx → ℂ) R, Φ.IsPieceFamily t u b F p Y₁ ρ₀ h₀ D s) {v : A.TermPiecePoint} {b' : A.PieceReading}
    (H' : ∀ D ∈ 𝒟, ∀ s ∈ ball (0 : Fin 3 → (C.pi n t.label.ord_le).Idx → ℂ) R, Φ.IsPieceFamily t v b' F p Y₁ ρ₀ h₀ D s) {τ : t.label.TermIdx}
    (hτ : τ ∈ t.action.termIdx t.label) (hY : t.action.readSupport τ ⊆ Y₁) : Φ.PieceValuesAgree t u b L F p τ v b' 𝒟 R :=
  fun D hD D' hD' s hs s' hs' hx ↦ termPieceFunction_eq_of_isPieceFamily ht hE hEc hFG (H D hD s hs) (H' D' hD' s' hs') hx hτ hY

/-- **The value of a term at the third configuration is holomorphic in the parameters**, if near every point `s₀` one reading `b'` with the same real members gives a holomorphic family which the terms read. The reading `b` itself
is not a holomorphic function of the parameters. -/
theorem analyticOnNhd_termPieceFunction_of_local (ht : t.IsDensityTerm Φ.c L Φ.Sp)
    (hE : ∀ (j : ℕ) (hj : j ≤ C.k), 1 ≤ j → j ≤ n → (L.E j hj).IsRegular G (Φ.Sp.regularPairs Φ.c j hj) (E₀ j) κ)
    (hEc : ∀ (j : ℕ) (hj : j ≤ C.k), 1 ≤ j → j ≤ n → (L.Ec j hj).IsRegularAlong G (Φ.Sp.derivedOver j hj) (Ec₀ j) κc) (hFG : ∀ i μ x, F i μ x ∈ G.lie) {D : t.label.ChainDomains} {R : ℝ}
    (H : ∀ s ∈ ball (0 : Fin 3 → (C.pi n t.label.ord_le).Idx → ℂ) R, Φ.IsPieceFamily t u b F p Y₁ ρ₀ h₀ D s)
    (Hloc : ∀ s₀ ∈ ball (0 : Fin 3 → (C.pi n t.label.ord_le).Idx → ℂ) R, ∃ b' : A.PieceReading, b'.member = b.member ∧ (∀ᶠ s in 𝓝 s₀, Φ.IsPieceFamily t u b' F p Y₁ ρ₀ h₀ D s) ∧
      ∃ S : Set (Fin 3 → (C.pi n t.label.ord_le).Idx → ℂ), IsOpen S ∧ s₀ ∈ S ∧ t.ReadsAlong Φ.c Φ.Sp Y₁ S (fun s ↦ (b'.read D s).pieceRep (u.pieceThird D s))
        (fun s ↦ (b'.read D s).gauge (u.pieceThird D s) * (b'.read D s).inputRotation) (fun s ↦ (b'.read D s).boundary (u.pieceThird D s)) F p)
    (hτ : τ ∈ t.action.termIdx t.label) (hY : t.action.readSupport τ ⊆ Y₁) : AnalyticOnNhd ℂ (Φ.termPieceFunction t u b L F p τ D) (ball 0 R) := by
  intro s₀ hs₀
  obtain ⟨b', hb', hfam, S, hS, hs₀S, hread⟩ := Hloc s₀ hs₀
  have h₁ : AnalyticAt ℂ (Φ.termPieceFunction t u b' L F p τ D) s₀ := hread.analyticOnNhd_termValue ht hE hEc hS hτ hY s₀ hs₀S
  refine h₁.congr ?_
  filter_upwards [hfam, isOpen_ball.mem_nhds hs₀] with s hs hsb
  exact termPieceFunction_eq_of_isPieceFamily ht hE hEc hFG hs (H s hsb) (Eventually.of_forall fun x ↦ by rw [hb']) hτ hY

/-- **The hypotheses of the pieces from local families** (Core, `def:term-pieces`(iii), `prop:chain-membership`(iii)). -/
theorem readsTermPiece_of_localFamilies (ht : t.IsDensityTerm Φ.c L Φ.Sp)
    (hE : ∀ (j : ℕ) (hj : j ≤ C.k), 1 ≤ j → j ≤ n → (L.E j hj).IsRegular G (Φ.Sp.regularPairs Φ.c j hj) (E₀ j) κ)
    (hEc : ∀ (j : ℕ) (hj : j ≤ C.k), 1 ≤ j → j ≤ n → (L.Ec j hj).IsRegularAlong G (Φ.Sp.derivedOver j hj) (Ec₀ j) κc) (hFG : ∀ i μ x, F i μ x ∈ G.lie) {𝒟 : Set t.label.ChainDomains} {R : ℝ}
    {hn : n ≤ Φ.D₀.toSeqDom.k} (hchain : ∀ s ∈ ball (0 : Fin 3 → (C.pi n t.label.ord_le).Idx → ℂ) R, ∀ᶠ x : ℝ in 𝓝 0, (b.member x).IsPieceChain 𝒟 {pieceParameterLine s x}) (hcomp : ∀ᶠ x in 𝓝 (0 : ℝ), (b.member x).PieceCompatible 𝒟 (ball (0 : Fin 3 → (C.pi n t.label.ord_le).Idx → ℂ) R))
    (H : ∀ D ∈ 𝒟, ∀ s ∈ ball (0 : Fin 3 → (C.pi n t.label.ord_le).Idx → ℂ) R, Φ.IsPieceFamily t u b F p A.readSites ρ₀ h₀ D s)
    (hread : ∀ D ∈ 𝒟, ∀ s ∈ ball (0 : Fin 3 → (C.pi n t.label.ord_le).Idx → ℂ) R, Φ.ReadsOldTerms t hn A.readSites ((b.read D s).pieceRep (u.pieceThird D s)))
    (Hloc : ∀ D ∈ 𝒟, ∀ s₀ ∈ ball (0 : Fin 3 → (C.pi n t.label.ord_le).Idx → ℂ) R, ∃ b' : A.PieceReading, b'.member = b.member ∧ (∀ᶠ s in 𝓝 s₀, Φ.IsPieceFamily t u b' F p A.readSites ρ₀ h₀ D s) ∧
      ∃ S : Set (Fin 3 → (C.pi n t.label.ord_le).Idx → ℂ), IsOpen S ∧ s₀ ∈ S ∧ t.ReadsAlong Φ.c Φ.Sp A.readSites S (fun s ↦ (b'.read D s).pieceRep (u.pieceThird D s))
        (fun s ↦ (b'.read D s).gauge (u.pieceThird D s) * (b'.read D s).inputRotation) (fun s ↦ (b'.read D s).boundary (u.pieceThird D s)) F p)
    (hτ : τ ∈ t.action.termIdx t.label) (hY : t.action.readSupport τ ⊆ A.readSites) : Φ.ReadsTermPiece t u b L F p τ hn 𝒟 R where
  chain := hchain
  compatible := hcomp
  values := valuesAgree_of_isPieceFamily ht hE hEc hFG H H hτ hY
  reads := hread
  analytic D hD _ := analyticOnNhd_termPieceFunction_of_local ht hE hEc hFG (H D hD) (Hloc D hD) hτ hY

end StepFrame

end CoreLean.WilsonLoop

end
