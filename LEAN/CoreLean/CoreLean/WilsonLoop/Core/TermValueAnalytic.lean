module

public import CoreLean.WilsonLoop.Core.TermPiece
public import CoreLean.WilsonLoop.Core.LumpedFamilyReading

/-!
# The value of an old term is holomorphic along a family of configurations

Core, `def:term-pieces`(iii), `prop:chain-membership`(iii): the third configuration, its rotation, and its boundary fields are holomorphic in the parameters of the pieces and in the parameter of the
segment to the real pairs. The value of an old term at them is holomorphic, since its pair stays in the domain of the term. The terms of the second family are holomorphic along the pairs over one gauge
field, which does not move with the parameters.

## Main statements

* `TermAction.readSupport`: the set on which a term reads the pair.
* `CoreTerm.ReadsAlong`: a holomorphic family of configurations, rotations, and boundary fields whose pairs lie in the domains of the terms.
* `CoreTerm.ReadsAlong.analyticOnNhd_termValue`: the value of a term along such a family is holomorphic.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Cubes CubeGrid Label

variable {N : ℕ} {C : CubeSystem} {n : ℕ}

namespace TermAction

variable {ℓ : Label C n} {Q : Type*} (T : TermAction N C Q)

/-- **The set on which a term reads the pair**: `Q_*(□)` for a cell term, the domain of a regular term, the enlarged domain of an `𝐑`-term, the support of a boundary term. The action of a coupling is a
function of the configuration without a domain. -/
def readSupport : ℓ.TermIdx → Finset (Site C.size)
  | .inl ⟨j, b⟩ => ℓ.lowerCellCube (ℓ.succ_le_k j) b
  | .inr (.inl ⟨j, _, X⟩) => (C.pi (j + 1) (ℓ.succ_le_k j)).unionSites X
  | .inr (.inr (.inl ⟨j, _, X⟩)) => (C.pi (j + 1) (ℓ.succ_le_k j)).unionSites X
  | .inr (.inr (.inr (.inl _))) => ∅
  | .inr (.inr (.inr (.inr (.inl ⟨j, X⟩)))) => (T.R (j + 1) (ℓ.succ_le_k j)).sites X
  | .inr (.inr (.inr (.inr (.inr ⟨j, X⟩)))) => (T.B (j + 1) (ℓ.succ_le_k j)).support X

end TermAction

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]

omit [CompactSpace G.carrier] in
/-- A function which is holomorphic along the families of pairs is holomorphic along the pairs of a holomorphic family of configurations with their currents. -/
theorem PairOn.HolomorphicAlong.analyticOnNhd_ofCurrent {m : ℕ} [NeZero m] {X : Finset (Site m)} {D : Set (PairOn N X)} {f : PairOn N X → ℂ} (hf : PairOn.HolomorphicAlong G Set.univ D f)
    (a : ℂ) (hG : G.LieInput) {S : Set V} (hS : IsOpen S) {U : V → Config N m} (hU : ∀ μ x, AnalyticOnNhd ℂ (fun v => (U v μ x : Matrix (Fin N) (Fin N) ℂ)) S)
    (hc : ∀ v ∈ S, ∀ μ x, U v μ x ∈ G.complexified) (hD : ∀ v ∈ S, PairOn.ofCurrent a hG X (U v) ∈ D) :
    AnalyticOnNhd ℂ (fun v => f (PairOn.ofCurrent a hG X (U v))) S := by
  intro v hv
  have he : ∀ᶠ w in 𝓝 v, w ∈ S := hS.eventually_mem hv
  exact HolomorphicAlongFamilies.analyticAt_comp (e := PairOn.toAmbient) hf (ψ := fun w => PairOn.ofCurrent a hG X (U w))
    (he.mono fun w hw => (PairOn.analyticAt_toAmbient_ofCurrent a hG X (U := U) (p₀ := w) (fun μ x => hU μ x w hw)).differentiableAt)
    (he.mono fun w hw => ⟨hD w hw, PairOn.memComplexified_ofCurrent a hG (hc w hw)⟩)

namespace CoreTerm

variable (t : CoreTerm C G n) (c : DensityConstants C G) (Sp : DensitySpaces N C)

/-- **A holomorphic family which the terms read** on the open set `S` of parameters: the configuration, the rotation, and the boundary fields are holomorphic with values in `G^c`, and for every term which
reads the pair on `Y₁` the pair lies in the domain of the term. The pairs which a term of the second family reads have one gauge field (Core, `def:derived-terms`(i)). -/
structure ReadsAlong (Y₁ : Finset (Site C.size)) (S : Set V) (U : V → Config N C.size) (r : V → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) (h : V → ScaleForms N C.size) (F : ScaleForms N C.size)
    (p : t.Pending) : Prop where
  config : ∀ μ x, AnalyticOnNhd ℂ (fun v => (U v μ x : Matrix (Fin N) (Fin N) ℂ)) S
  config_mem : ∀ v ∈ S, ∀ μ x, U v μ x ∈ G.complexified
  rotation : ∀ x, AnalyticOnNhd ℂ (fun v => (r v x : Matrix (Fin N) (Fin N) ℂ)) S
  rotation_mem : ∀ v ∈ S, ∀ x, r v x ∈ G.complexified
  field : ∀ i μ x, AnalyticOnNhd ℂ (fun v => h v i μ x) S
  regular : ∀ (j : ℕ) (hj : j ≤ C.k), 1 ≤ j → j ≤ n → ∀ X ∈ Cubes.domains (C.pi j hj).num, (C.pi j hj).unionSites X ⊆ t.label.Λ j → (C.pi j hj).unionSites X ⊆ Y₁ →
    ∀ v ∈ S, PairOn.ofCurrent (C.spacing 0 : ℂ) c.hG ((C.pi j hj).unionSites X) (U v) ∈ Sp.regularPairs c j hj X
  derived : ∀ (j : ℕ) (hj : j ≤ C.k), 1 ≤ j → j ≤ n → ∀ X ∈ Cubes.domains (C.pi j hj).num, (C.pi j hj).unionSites X ⊆ t.label.Λ j → (C.pi j hj).unionSites X ⊆ Y₁ →
    ∃ U₀ : Config N C.size, ∀ v ∈ S, (PairOn.ofCurrent (C.spacing 0 : ℂ) c.hG ((C.pi j hj).unionSites X) (U v), U₀) ∈ Sp.derivedOver j hj X
  rTerm : ∀ (j : Fin n), ∀ X ∈ t.action.rDomains t.label j, (t.rFamily j).sites X ⊆ Y₁ →
    ∀ v ∈ S, PairOn.ofCurrent (C.spacing 0 : ℂ) c.hG ((t.rFamily j).sites X) (U v) ∈ (t.rFamily j).domain X
  boundary : ∀ (j : Fin n), ∀ X ∈ t.label.boundaryDomains j, (t.bFamily j).support X ⊆ Y₁ →
    ∀ v ∈ S, (PairOn.ofCurrent (C.spacing 0 : ℂ) c.hG ((t.bFamily j).support X) (U v), r v, fun i : Fin (j + 1) => h v (i + 1)) ∈ (t.bFamily j).domain X F p

variable {t c Sp}

/-- **The value of an old term is holomorphic along a family which it reads** (Core, `def:term-pieces`(iii)). -/
theorem ReadsAlong.analyticOnNhd_termValue {Dc : DensityCouplings N C} (ht : t.IsDensityTerm c Dc Sp) {E₀ Ec₀ : ℕ → ℝ} {κ κc : ℝ}
    (hE : ∀ (j : ℕ) (hj : j ≤ C.k), 1 ≤ j → j ≤ n → (Dc.E j hj).IsRegular G (Sp.regularPairs c j hj) (E₀ j) κ)
    (hEc : ∀ (j : ℕ) (hj : j ≤ C.k), 1 ≤ j → j ≤ n → (Dc.Ec j hj).IsRegularAlong G (Sp.derivedOver j hj) (Ec₀ j) κc)
    {Y₁ : Finset (Site C.size)} {S : Set V} (hS : IsOpen S) {U : V → Config N C.size} {r : V → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {h : V → ScaleForms N C.size}
    {F : ScaleForms N C.size} {p : t.Pending} (H : t.ReadsAlong c Sp Y₁ S U r h F p) {τ : t.label.TermIdx} (hτ : τ ∈ t.action.termIdx t.label) (hY : t.action.readSupport τ ⊆ Y₁) :
    AnalyticOnNhd ℂ (fun v => (t.action.withPieceRotation (r v)).termValue Dc (C.spacing 0 : ℂ) c.hG (U v) F p (h v) τ) S := by
  have hbase : ∀ (j : ℕ) (hj : j ≤ C.k) (z : (C.cells j hj).Idx) (X : Finset (C.pi j hj).Idx), X ∈ t.label.baseDomains hj z →
      X ∈ Cubes.domains (C.pi j hj).num ∧ z ∈ (C.cells j hj).pointsIn ((C.pi j hj).unionSites X) ∧ (C.pi j hj).unionSites X ⊆ t.label.Λ j := fun _ _ _ _ hX => mem_filter.1 hX
  rcases τ with ⟨j, b⟩ | ⟨j, z, X⟩ | ⟨j, z, X⟩ | ⟨j, z⟩ | ⟨j, X⟩ | ⟨j, X⟩
  · -- a cell term
    refine LumpedOscillation.analyticOnNhd_bodyCell (V := V) (C := C) (n := n) (ℓ := t.label) (hj := t.label.succ_le_k j) (D := Dc) (A := Sp.regularPairs c (j + 1) (t.label.succ_le_k j)) hS (C.spacing 0 : ℂ) c.hG
      (t.action.withPieceRotation 1) (hE (j + 1) (t.label.succ_le_k j) (Nat.succ_pos _) j.isLt) (b := b) (U := U) H.config H.config_mem fun y hy _ X hX v hv => ?_
    obtain ⟨hd, -, hΛ⟩ := hbase (j + 1) (t.label.succ_le_k j) y X (mem_filter.1 hX).1
    exact H.regular (j + 1) (t.label.succ_le_k j) (Nat.succ_pos _) j.isLt X hd hΛ
      ((Label.unionSites_subset_lowerCellCube ((CubeGrid.mem_pointsIn).1 hy) hX).trans hY) v hv
  · -- a regular term of the first family
    simp only [TermAction.termIdx, inr_mem_disjSum, inl_mem_disjSum, mem_sigma] at hτ
    obtain ⟨hd, hz, hΛ⟩ := hbase (j + 1) (t.label.succ_le_k j) z X (Label.singleDomains_subset (ℓ := t.label) j z hτ.2.2)
    exact ((((hE (j + 1) (t.label.succ_le_k j) (Nat.succ_pos _) j.isLt).holomorphicNear X hd z hz).holomorphicOn.holomorphicAlong (𝒜 := Set.univ)).analyticOnNhd_ofCurrent (C.spacing 0 : ℂ) c.hG hS (U := U)
      H.config H.config_mem (H.regular (j + 1) (t.label.succ_le_k j) (Nat.succ_pos _) j.isLt X hd hΛ hY)).sub analyticOnNhd_const
  · -- a regular term of the second family
    simp only [TermAction.termIdx, inr_mem_disjSum, inl_mem_disjSum, mem_sigma] at hτ
    obtain ⟨hd, hz, hΛ⟩ := hbase (j + 1) (t.label.succ_le_k j) z X hτ.2.2
    obtain ⟨U₀, hU₀⟩ := H.derived (j + 1) (t.label.succ_le_k j) (Nat.succ_pos _) j.isLt X hd hΛ hY
    exact (((hEc (j + 1) (t.label.succ_le_k j) (Nat.succ_pos _) j.isLt).holomorphicAlong X hd z hz U₀).analyticOnNhd_ofCurrent (C.spacing 0 : ℂ) c.hG hS (U := U) H.config H.config_mem hU₀).sub
      analyticOnNhd_const
  · -- the action of a coupling
    have h1 : AnalyticOnNhd ℂ (fun v => weightedAction (t.action.cutoff (j + 1) * (C.cells (j + 1) (t.label.succ_le_k j)).hat z) (U v)) S :=
      LumpedOscillation.analyticOnNhd_bodyAction (V := V) (S := S) (t.action.cutoff (j + 1) * (C.cells (j + 1) (t.label.succ_le_k j)).hat z) (U := U) H.config
    have h2 : AnalyticOnNhd ℂ (fun v => -(((if (j : ℕ) + 1 = n then Dc.β (j + 1) + Dc.βc (j + 1) else Dc.βc (j + 1) : ℝ) : ℂ) *
        weightedAction (t.action.cutoff (j + 1) * (C.cells (j + 1) (t.label.succ_le_k j)).hat z) (U v))) S := (analyticOnNhd_const.mul h1).neg
    exact h2
  · -- an `𝐑`-term
    simp only [TermAction.termIdx, inr_mem_disjSum, inl_mem_disjSum, mem_sigma] at hτ
    have h1 : AnalyticOnNhd ℂ (fun v => t.rFamily j X (PairOn.ofCurrent (C.spacing 0 : ℂ) c.hG ((t.rFamily j).sites X) (U v))) S :=
      ((ht.rTerm j).holomorphicAlong X (TermAction.mem_rDomains.1 hτ.2).1).analyticOnNhd_ofCurrent (C.spacing 0 : ℂ) c.hG hS (U := U) H.config H.config_mem (H.rTerm j X hτ.2 hY)
    have h2 : AnalyticOnNhd ℂ (fun v => t.rFamily j X (PairOn.ofCurrent (C.spacing 0 : ℂ) c.hG ((t.rFamily j).sites X) (U v)) -
        t.rFamily j X (PairOn.ofCurrent (C.spacing 0 : ℂ) c.hG ((t.rFamily j).sites X) 1)) S := h1.sub analyticOnNhd_const
    exact h2
  · -- a boundary term
    simp only [TermAction.termIdx, inr_mem_disjSum, mem_sigma] at hτ
    obtain ⟨ρ, hB, -⟩ := ht.boundary j
    intro v hv
    have he : ∀ᶠ w in 𝓝 v, w ∈ S := hS.eventually_mem hv
    have hm := H.boundary j X hτ.2 hY
    have hfield : ∀ w ∈ S, AnalyticAt ℂ (fun w => (fun i : Fin (j + 1) => h w (i + 1) : Fin (j + 1) → Form1 N C.size)) w := fun w hw =>
      analyticAt_pi_iff.2 fun i => analyticAt_pi_iff.2 fun μ => analyticAt_pi_iff.2 fun x => H.field (i + 1) μ x w hw
    have hrot : ∀ w ∈ S, AnalyticAt ℂ (fun w => (fun x => (r w x : Matrix (Fin N) (Fin N) ℂ))) w := fun w hw => analyticAt_pi_iff.2 fun x => H.rotation x w hw
    have h1 := (hB.toIsBoundaryShape.holomorphicAlong X hτ.2 F p).analyticAt_comp
      (ψ := fun w => ((PairOn.ofCurrent (C.spacing 0 : ℂ) c.hG ((t.bFamily j).support X) (U w), r w, fun i : Fin (j + 1) => h w (i + 1)) :
        PairOn N ((t.bFamily j).support X) × (Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) × (Fin (j + 1) → Form1 N C.size))) (v₀ := v)
      (he.mono fun w hw => ((PairOn.analyticAt_toAmbient_ofCurrent (C.spacing 0 : ℂ) c.hG ((t.bFamily j).support X) (U := U) (p₀ := w) (fun μ x => H.config μ x w hw)).prod
        ((hrot w hw).prod (hfield w hw))).differentiableAt)
      (he.mono fun w hw => ⟨hm w hw, PairOn.memComplexified_ofCurrent (C.spacing 0 : ℂ) c.hG (H.config_mem w hw), H.rotation_mem w hw,
        fun i μ x hx => ((hB.toIsBoundaryShape.domain_admissible X hτ.2 F p _ (hm w hw)).2 i μ x hx).1⟩)
    refine h1.congr (Filter.Eventually.of_forall fun w => ?_)
    simp only [Function.comp_apply, TermAction.termValue, TermAction.withPieceRotation, mul_one]

end CoreTerm

end CoreLean.WilsonLoop

end
