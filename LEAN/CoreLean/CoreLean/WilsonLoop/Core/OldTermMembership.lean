module

public import CoreLean.WilsonLoop.Core.DensityDefined
public import CoreLean.WilsonLoop.Core.StrictRoot

@[expose] public section

/-!
# A gauge field with its own current in the domains of the old terms

Core, `def:density`(v), `prop:chain-membership`: the boundary terms and the relic terms of a density are defined at the pairs of the constructions, with every admissible rotation and every boundary
field (`CoreTerm.IsDefinedOnMoves`). A gauge field which is regular in the layers and joined to real pairs with its own current gives such a pair, with the move by the form zero and the rotation `1`.

* `BoundaryFamily.mem_domain_of_cut`: the domain of the transported term on the support of the label, and that of the term.
* `CoreTerm.mem_oldTerm_domain`: **the pair `(U, J(U))` lies in the domain of a term**, on the lattice of the sequence.
* `CoreTerm.IsDefinedOnMoves.background_mem`: **the clauses of `def:density`(v) on the boundary terms and the relic terms**, on the lattice of the density.
-/

open Set Filter

open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedUnit Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage WalkLocal PairConcrete WalkFamilies WalkBridge RetainedSmallField SequenceOperators BlockFormDirichlet BlockFormDirichlet.LayerBump
open Cubes CubeGrid Blocks

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {n : ℕ} {R₁ : ℕ} [NeZero R₁]

omit [CompactSpace G.carrier] in
/-- **The domain of a term which reads the pairs on `W` only**: if the pair of a gauge field with its current, the rotation `1`, and the boundary fields belong to the domain of the cut term on the lattice of
the sequence, they belong to that of the term on the lattice of the density. -/
theorem BoundaryFamily.mem_domain_of_cut {P : Type*} {D : DomainSeq C.toScales C.eM C.eM_le_mT R₁} {hn : n ≤ D.toSeqDom.k} (i : FinerIdx (S := D.toSeqDom) hn)
    {B : BoundaryFamily N (C.pi i.1 ((Nat.lt_succ_iff.1 i.1.2).trans hn)) i.1 P} {𝒟 : Set (Finset (C.pi i.1 ((Nat.lt_succ_iff.1 i.1.2).trans hn)).Idx)} {W : Finset (Site C.size)} (hR : B.ReadsOn 𝒟 W)
    (hX : i.2 ∈ 𝒟) (hG : G.LieInput) (a : ℂ) {U : Config N C.size} {F : ScaleForms N C.size} {p : P} {h : ScaleForms N C.size}
    (hm : (pairRestrict _ (U.cast D.size_eq_N0, current a hG (U.cast D.size_eq_N0)), 1, fun l : Fin i.1 => Form1.cast D.size_eq_N0 (h (l + 1))) ∈
      ((B.cut W).castGrid D.size_eq_N0 (FinerIdx.grid hn i.1) rfl).domain i.2 (fun l => Form1.cast D.size_eq_N0 (F l)) p) :
    (PairOn.ofCurrent a hG _ U, 1, fun l : Fin i.1 => h (l + 1)) ∈ B.domain i.2 F p := by
  rw [← form1_cast_current a hG D.size_eq_N0 U] at hm
  have h1 := (((B.cut W).castGrid_spec D.size_eq_N0 (FinerIdx.grid hn i.1) rfl (TermAction.sameCubes_grid D hn i)).1 F p _).1.1 hm
  have key : ∀ {m : ℕ} (e : C.size = m) (A : Form1 N C.size) μ x, Form1.cast e A μ (x.cast e) = A μ x := by rintro _ rfl A μ x; rfl
  have key' : ∀ {m : ℕ} (e : C.size = m) μ (x : Site C.size), U.cast e μ (x.cast e) = U μ x := by rintro _ rfl μ x; rfl
  have h2 : (show PairOn N ((B.cut W).support i.2) from (PairOn.ofCurrent a hG (B.support i.2) U).restrict Finset.inter_subset_left, (1 : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ), fun l : Fin i.1 => h (l + 1)) ∈
      (B.cut W).domain i.2 F p := by
    refine Set.mem_of_eq_of_mem ?_ h1
    refine Prod.ext ?_ (Prod.ext rfl ?_)
    · exact congrArg₂ PairOn.mk (funext fun b => (key' _ _ _).symm) (funext fun b => (key D.size_eq_N0 (current a hG U) b.1.1 b.1.2).symm)
    · exact funext fun l => funext fun μ => funext fun x => (key _ _ _ _).symm
  have h3 := (hR.cut_iff hX (PairOn.ofCurrent a hG _ U) F p 1 fun l => h (l + 1)).1.1 h2
  rwa [show cutRot W (1 : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) = 1 from funext fun x => ite_self _] at h3

namespace CoreTerm

variable {t : CoreTerm C G n} {c : DensityConstants C G} {D₀ : DomainSeq C.toScales C.eM C.eM_le_mT R₁} {hn : n ≤ D₀.toSeqDom.k} {hG : G.LieInput} {Q : PairSetting hG D₀.toSeqDom} {ρ : StepRadii}
  {𝓡 : Set (Root D₀.toSeqDom N)} {Da : ℕ} {θmv τ : ℕ → ℝ} {𝔉 : Set (ScaleForms N (SequenceAverages.N0 D₀.toSeqDom))}

/-- **A gauge field with its own current lies in the domain of a term** which is defined at the moved pairs, on the lattice of the sequence: the move is that by the form zero, and the rotation is `1`. -/
theorem mem_oldTerm_domain {i : FinerIdx (S := D₀.toSeqDom) hn ⊕ {r // r ∈ t.label.relics}} {lam : ℝ} (hdef : t.IsDefinedAt c D₀ hn Q ρ 𝓡 Da θmv τ 𝔉 i lam) (hlam : 0 ≤ lam)
    (hθmv : ∀ m, 0 ≤ θmv m) (hρ₂ : ∀ m, 0 ≤ c.collection.ρ₂ m) (hrot : ∀ m, 1 ≤ m → m ≤ n → 0 ≤ c.rotationRadius m)
    {U : Config N (SequenceAverages.N0 D₀.toSeqDom)} {F : ScaleForms N C.size} (hF : (fun l => Form1.cast D₀.size_eq_N0 (F l)) ∈ 𝔉) (hFl : ∀ l μ x, F l μ x ∈ G.lie) (p : t.Pending)
    {Ω : ℕ → Set (Tor (ellT D₀.toSeqDom.L D₀.toSeqDom.mT))} (hΩ : ∀ l ≤ n, Ω l = C.toScales.toTorus (t.label.Ω l)) {h : ScaleForms N C.size}
    (hh : ∀ l, 1 ≤ l → l ≤ n → ∀ μ x, h l μ x ∈ G.lie ∧ ‖h l μ x‖ < c.boundaryFieldRadius l / 2)
    (hJ : PairData.IsJoined Q ρ 𝓡 .strict ⟨(t.action.bdIdx t.label D₀ hn i).1, Ω, C.toScales.toTorus (t.oldSupport D₀ hn i ∩ t.label.support), U, current (aC D₀.toSeqDom) hG U, U⟩)
    (hroom : PairData.HasRoom Q ρ n (ρ.θ * ρ.β / 8) {z | ∃ q ∈ t.oldRegions D₀ hn i, z ∈ anchorSites D₀ Da q}
      (⟨(t.action.bdIdx t.label D₀ hn i).1, Ω, C.toScales.toTorus (t.oldSupport D₀ hn i ∩ t.label.support), U, current (aC D₀.toSeqDom) hG U, U⟩ : PairData D₀.toSeqDom N))
    (hreg : IsRegularIn hG D₀.toSeqDom τ (t.action.bdIdx t.label D₀ hn i).1 Ω (t.marginZone D₀ hn i) U) :
    (pairRestrict ((t.oldTerm c D₀ hn lam (t.ownLayers D₀ hn i) i).B.support (t.oldTerm c D₀ hn lam (t.ownLayers D₀ hn i) i).X) (U, current (aC D₀.toSeqDom) hG U), 1,
      fun l : Fin (t.action.bdIdx t.label D₀ hn i).1 => Form1.cast D₀.size_eq_N0 (h (l + 1))) ∈
        (t.oldTerm c D₀ hn lam (t.ownLayers D₀ hn i) i).B.domain (t.oldTerm c D₀ hn lam (t.ownLayers D₀ hn i) i).X (fun l => Form1.cast D₀.size_eq_N0 (F l)) p := by
  have hin : ((t.action.bdIdx t.label D₀ hn i).1 : ℕ) ≤ n := Nat.lt_succ_iff.1 (t.action.bdIdx t.label D₀ hn i).1.2
  have key : ∀ {m : ℕ} (e : C.size = m) (A : Form1 N C.size) μ (x : Site m), Form1.cast e A μ x = A μ (x.cast e.symm) := by rintro _ rfl A μ x; rfl
  let P : PairData D₀.toSeqDom N := ⟨(t.action.bdIdx t.label D₀ hn i).1, Ω, C.toScales.toTorus (t.oldSupport D₀ hn i ∩ t.label.support), U, current (aC D₀.toSeqDom) hG U, U⟩
  have hP : P.move hG (t.action.bdIdx t.label D₀ hn i).1 Ω (C.toScales.toTorus (t.oldSupport D₀ hn i ∩ t.label.support)) 0 0 = P := P.move_zero _ _ _
  have h1 := hdef.2 (fun l => Form1.cast D₀.size_eq_N0 (F l)) hF (fun l μ x => by rw [key]; exact hFl _ _ _) p n le_rfl P Ω (fun l hl => hΩ l (hl.trans hin)) 0 (hP.symm ▸ hJ) (hP.symm ▸ hroom)
    (fun q _ => ⟨fun μ z _ _ => ?_, fun μ ν z _ _ => ?_⟩) hreg 1 (fun l : Fin (t.action.bdIdx t.label D₀ hn i).1 => Form1.cast D₀.size_eq_N0 (h (l + 1))) (fun x _ => ⟨G.complexified.one_mem, fun l hl1 hl _ _ => adBound_one ?_⟩)
    (fun q _ y _ _ => anchorBound_one ?_) fun l μ x _ => ?_
  · exact (congrArg (fun P' : PairData D₀.toSeqDom N => (pairRestrict ((t.oldTerm c D₀ hn lam (t.ownLayers D₀ hn i) i).B.support (t.oldTerm c D₀ hn lam (t.ownLayers D₀ hn i) i).X) (P'.Ub, P'.J), 1,
      fun l : Fin (t.action.bdIdx t.label D₀ hn i).1 => Form1.cast D₀.size_eq_N0 (h (l + 1))) ∈ (t.oldTerm c D₀ hn lam (t.ownLayers D₀ hn i) i).B.domain (t.oldTerm c D₀ hn lam (t.ownLayers D₀ hn i) i).X (fun l => Form1.cast D₀.size_eq_N0 (F l)) p) hP).mp h1
  · rw [Pi.zero_apply, Pi.zero_apply, norm_zero, mul_zero]
    exact mul_nonneg (hθmv _) (by positivity)
  · rw [show Transports.gradU (aC D₀.toSeqDom) P.U (0 : Form1 N (SequenceAverages.N0 D₀.toSeqDom)) (μ, ν) z = 0 by simp [Transports.gradU, Dfw, Ad], Pi.zero_apply, Pi.zero_apply, norm_zero, mul_zero, mul_zero, add_zero]
    exact mul_nonneg (hθmv _) (by positivity)
  · exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg hlam (hrot l hl1 (hl.trans hin))) (by positivity))
  · exact mul_nonneg (mul_nonneg hlam (mul_nonneg C.anchorConst_pos.le (hρ₂ _))) (by positivity)
  · have h2 := hh (l + 1) (Nat.succ_pos _) (l.isLt.trans_le hin) μ (x.cast D₀.size_eq_N0.symm)
    rw [show (fun l : Fin (t.action.bdIdx t.label D₀ hn i).1 => Form1.cast D₀.size_eq_N0 (h (l + 1))) l μ x = h (l + 1) μ (Site.cast D₀.size_eq_N0.symm x) from key _ _ _ _]
    refine ⟨G.lie_subset_lieC h2.1, h2.2.trans_le ?_⟩
    have h3 : 0 ≤ c.boundaryFieldRadius (l + 1) := by linarith only [h2.2, norm_nonneg (h (l + 1) μ (x.cast D₀.size_eq_N0.symm))]
    have h4 : 0 ≤ lam * (2⁻¹ : ℝ) ^ (((t.oldTerm c D₀ hn lam (t.ownLayers D₀ hn i) i).j : ℕ) - (l + 1)) := mul_nonneg hlam (by positivity)
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_right h3 (le_add_of_nonneg_right h4)) zero_le_two

/-- **The background lies in the domains of the boundary terms and of the relic terms** (`def:density`(v)) of a term which is defined at the moved pairs, if on every set of sites in the support, at every scale
`j ≤ n`, the background with its own current is joined to real pairs with the strict radii and has the room near the anchors, and if it is regular in the layers on `W⁺`. -/
theorem IsDefinedOnMoves.background_mem (hdef : t.IsDefinedOnMoves c D₀ hn Q ρ 𝓡 Da θmv τ 𝔉)
    (hRB : ∀ j : Fin n, (t.bFamily j).ReadsOn (t.label.boundaryDomains j) t.label.support)
    (hRr : ∀ r (hr : r ∈ t.label.relics), (t.relicTerm r hr).term.ReadsOn {{(t.relicTerm r hr).cube}} t.label.support)
    (hθmv : ∀ m, 0 ≤ θmv m) (hρ₂ : ∀ m, 0 ≤ c.collection.ρ₂ m) (hrot : ∀ m, 1 ≤ m → m ≤ n → 0 ≤ c.rotationRadius m)
    {U : Config N C.size} {F : ScaleForms N C.size} (hF : (fun l => Form1.cast D₀.size_eq_N0 (F l)) ∈ 𝔉) (hFl : ∀ l μ x, F l μ x ∈ G.lie) (p : t.Pending)
    {Ω : ℕ → Set (Tor (ellT D₀.toSeqDom.L D₀.toSeqDom.mT))} (hΩ : ∀ l ≤ n, Ω l = C.toScales.toTorus (t.label.Ω l)) {h : ScaleForms N C.size}
    (hh : ∀ l, 1 ≤ l → l ≤ n → ∀ μ x, h l μ x ∈ G.lie ∧ ‖h l μ x‖ < c.boundaryFieldRadius l / 2)
    (hJ : ∀ j ≤ n, ∀ A : Finset (Site C.size), PairData.IsJoined Q ρ 𝓡 .strict
      ⟨j, Ω, C.toScales.toTorus (A ∩ t.label.support), U.cast D₀.size_eq_N0, current (aC D₀.toSeqDom) hG (U.cast D₀.size_eq_N0), U.cast D₀.size_eq_N0⟩)
    (hroom : ∀ j ≤ n, ∀ (A : Finset (Site C.size)) (Zs : Set (Tor (ellT D₀.toSeqDom.L D₀.toSeqDom.mT))), PairData.HasRoom Q ρ n (ρ.θ * ρ.β / 8) Zs
      (⟨j, Ω, C.toScales.toTorus (A ∩ t.label.support), U.cast D₀.size_eq_N0, current (aC D₀.toSeqDom) hG (U.cast D₀.size_eq_N0), U.cast D₀.size_eq_N0⟩ : PairData D₀.toSeqDom N))
    (hreg : IsRegularIn hG D₀.toSeqDom τ n Ω (latSupport D₀.toSeqDom (Site.cast D₀.size_eq_N0 '' (t.label.supportPlus : Set (Site C.size)))) (U.cast D₀.size_eq_N0)) :
    (∀ (j : Fin n), ∀ X ∈ t.label.boundaryDomains j,
      (PairOn.ofCurrent (aC D₀.toSeqDom) hG _ U, 1, fun i : Fin _ => h (i + 1)) ∈ (t.action.B (j + 1) (t.label.succ_le_k j)).domain X F p) ∧
    ∀ r (hr : r ∈ t.label.relics), (PairOn.ofCurrent (aC D₀.toSeqDom) hG _ U, 1, fun i : Fin _ => h (i + 1)) ∈
      (t.action.relic r (t.label.relic_scale_le_k hr)).term.domain {(t.action.relic r (t.label.relic_scale_le_k hr)).cube} F p := by
  have key : ∀ i ∈ TermAction.bdSet t.label D₀ hn, (pairRestrict _ (U.cast D₀.size_eq_N0, current (aC D₀.toSeqDom) hG (U.cast D₀.size_eq_N0)), 1,
      fun l : Fin (t.action.bdIdx t.label D₀ hn i).1 => Form1.cast D₀.size_eq_N0 (h (l + 1))) ∈
        ((t.action.cut t.label.support).bdFam t.label D₀ hn i).domain (t.action.bdIdx t.label D₀ hn i).2 (fun l => Form1.cast D₀.size_eq_N0 (F l)) p := fun i hi => by
    obtain ⟨lam, hlam, h1⟩ := hdef i hi
    have hin : ((t.action.bdIdx t.label D₀ hn i).1 : ℕ) ≤ n := Nat.lt_succ_iff.1 (t.action.bdIdx t.label D₀ hn i).1.2
    exact (mem_oldTerm_domain h1 (by rcases hlam with h | h <;> rw [h] <;> norm_num) hθmv hρ₂ hrot hF hFl p hΩ hh (hJ _ hin _) (hroom _ hin _ _)
      (hreg.mono hin (fun _ _ => subset_rfl) inter_subset_right)).1
  refine ⟨fun j X hX => ?_, fun r hr => ?_⟩
  · exact BoundaryFamily.mem_domain_of_cut (D := D₀) (hn := hn) ⟨j.succ, X⟩ (hRB j) hX hG _
      (key (.inl ⟨j.succ, X⟩) (Finset.inl_mem_disjSum.2 (Finset.mem_sigma.2 ⟨Finset.mem_univ _, hX⟩)))
  · exact BoundaryFamily.mem_domain_of_cut (D := D₀) (hn := hn) (t.action.relicIdx t.label D₀ hn ⟨r, hr⟩) (hRr r hr) rfl hG _
      (key (.inr ⟨r, hr⟩) (Finset.inr_mem_disjSum.2 (Finset.mem_attach _ _)))

end CoreTerm

end CoreLean.WilsonLoop

end
