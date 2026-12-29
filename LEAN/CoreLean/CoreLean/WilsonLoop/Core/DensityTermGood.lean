module

public import CoreLean.WilsonLoop.Core.DensityMargin
public import CoreLean.WilsonLoop.Core.StepArgMove
public import CoreLean.WilsonLoop.Core.JoinedDefined
public import CoreLean.WilsonLoop.Core.BoundaryBondBlocks

@[expose] public section

/-!
# The boundary and relic terms of a density are defined near the arguments of a joined pair

Core, `thm:step-density`(iii) with `prop:boundary-potentials-pairs`: the arguments of a step near the representatives of a joined pair of the scale `n + 1` lie in the set at which the
potential of the old boundary and relic terms is formed (`IsDensityTerm.isArgPotential`). The hypotheses on the term are its shape and the clause on its domain, in the form in which
`CoreTerm.IsDefinedOnMoves.of_layers` gives them; those on the pair are the gauges (E2) over the term (`CoreTerm.exists_layerGauges_marginZone`), the regularity of its gauge field, and the
bounds of a step's argument.

* `DomainSeq.exists_block_of_mem_blockHull`: a site of the hull of a set lies in a block of the old sequence with a site of the set.
* `IsDensityTerm.bdTerm_dom_subset`, `IsDensityTerm.bdTerm_inner_subset`: the sets of an old term with links.
* `IsStepArg.smallMove`: the arguments with the bounds of a step give small moves on blocks.
* `isStepArg_of_formed`: the gauge field and the form of a formed pair on the bonds of its domain have the bounds of a step's argument.
* `MovePair.realPoint`: over a joined pair there is a real pair with the same gauge field in the domain of the term (`lem:real-point`).
* `IsDensityTerm.movePair`: the pair which a step moves over an old term.
* `IsDensityTerm.oldTerm_isGoodAt`: an old term is defined near the representatives of a joined pair.
-/

open Set Filter
open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedUnit Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage WalkLocal PairConcrete WalkFamilies WalkBridge RetainedSmallField SequenceOperators BlockFormDirichlet BlockFormDirichlet.LayerBump
open Cubes CubeGrid Blocks

/-- A site of the hull of a set lies in a block of the old sequence with a site of the set. -/
theorem DomainSeq.exists_block_of_mem_blockHull {C : CubeSystem} {R₀ : ℕ} [NeZero R₀] {D : DomainSeq C.toScales C.eM C.eM_le_mT R₀} {n : ℕ} {A : Finset (Site C.size)} {x : Site C.size}
    (hx : x ∈ D.blockHull n A) : ∃ y ∈ A, ∃ p : BPt (oldSeq D.toSeqDom n), (oldSeq D.toSeqDom n).ef (y.cast D.size_eq_N0) ∈ (oldSeq D.toSeqDom n).Δy p.val ∧
      (oldSeq D.toSeqDom n).ef (x.cast D.size_eq_N0) ∈ (oldSeq D.toSeqDom n).Δy p.val := by
  obtain ⟨-, y, hy, h⟩ := Finset.mem_filter.1 hx
  have key : ∀ T : SeqDom, T = (D.truncate n).toSeqDom → ∀ h0 : C.size = SequenceAverages.N0 T, ∃ p : BPt T, T.ef (y.cast h0) ∈ T.Δy p.val ∧ T.ef (x.cast h0) ∈ T.Δy p.val := by
    rintro T rfl h0
    exact ⟨determiningBlockOfFine (D.truncate n).toSeqDom (y.cast h0), mem_determiningBlockOfFine _ _, ((D.truncate n).ef_mem_Δy_determiningBlockOfFine_iff x y).2 h⟩
  exact ⟨y, hy, key _ (oldSeq_toSeqDom D n) D.size_eq_N0⟩

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

/-- **An argument with the bounds of a step gives small moves on the blocks** whose neighbourhoods lie in the sets of the bounds. -/
theorem IsStepArg.smallMove {S : SeqDom} {n : ℕ} {hG : G.LieInput} {Yt Ys : Set (Tor (ellT S.L S.mT))} {βd t₀ n' γ₀ c : ℝ} {U : Config N (SequenceAverages.N0 S)} {A p : Form1 N (SequenceAverages.N0 S)}
    {K : Form2 N (SequenceAverages.N0 S)} {ψ : Form0 N (SequenceAverages.N0 S)} (h : IsStepArg hG S Yt Ys βd t₀ n' γ₀ U A K ψ p) {𝔅 : Set (BPt (oldSeq S n))}
    (hRM : 2 * (S.L : ℝ) ≤ (((oldSeq S n).R * S.L ^ S.mM : ℕ) : ℝ)) (ht₀ : 0 ≤ t₀) (htc : (S.L : ℝ) ^ 2 * t₀ ≤ c) (hn' : n' < c) (hc0 : 0 ≤ c)
    (hU : ∀ μ x, U μ x ∈ G.carrier) (hA : ∀ μ x, A μ x ∈ G.lieC)
    (hYt : ∀ p ∈ 𝔅, 1 ≤ p.val.1 → ∀ x : Site (SequenceAverages.N0 S), S.ef x ∈ (oldSeq S n).Ω (p.val.1 - 1) → dist (S.ef x) p.val.2 ≤ 2 * sp S.L S.k p.val.1 → S.ef x ∈ Yt)
    (hYs : ∀ x ∈ blockSet (oldSeq S n) 𝔅, S.ef x ∈ Ys) :
    SmallMove G (oldSeq S n) c U A 0 t₀ 𝔅 ∧ ∀ μ y, y ∈ blockSet (oldSeq S n) 𝔅 → y + unit _ μ ∈ blockSet (oldSeq S n) 𝔅 → vectorBlockSpacing (oldSeq S n) y * ‖A μ y‖ < c := by
  obtain ⟨k1, k2⟩ := smallMove_of_bounds (G := G) hRM ht₀ htc hn'.le hc0 hU hA (G.lieCSubmodule hG).zero_mem h.plaq (fun μ x hx =>
    (mul_le_mul_of_nonneg_left (norm_le_pi_norm (fun μ => A μ x) μ) (vectorBlockSpacing_pos S x).le).trans (h.vector x hx).1) hYt hYs
  exact ⟨k1, fun μ y hy _ => (k2 μ y hy).trans_lt hn'⟩

/-- **The gauge field of a formed pair and its form on the bonds of its domain have the bounds of a step's argument**, if the gauge field is regular on the margin. -/
theorem isStepArg_of_formed {S : SeqDom} {hG : G.LieInput} {R' : ℕ} {hR' : 1 ≤ R'} {Ω' : ℕ → Set (Tor (ellT S.L S.mT))} {h0 : Ω' 0 = univ} {h1 : ∀ j, Ω' (j + 1) ⊆ Ω' j} {h2 : ∀ j, S.k < j → Ω' j = ∅}
    {h3 : ∀ j, 1 ≤ j → j ≤ S.k → ∃ C : Set (Tor (ellT S.L S.mT)), C ⊆ Lat (ellT S.L S.mT) ((S.L ^ S.mM : ℕ) * sp S.L S.k j) ∧ Ω' j = ⋃ c ∈ C, cell ((S.L ^ S.mM : ℕ) * sp S.L S.k j) c}
    {h4 : ∀ j, 1 ≤ j → j < S.k → (Ω' j)ᶜ.Nonempty → (Ω' (j + 1)).Nonempty → ((R' * S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k j < setDist (Ω' j)ᶜ (Ω' (j + 1))}
    {Q : PairSetting hG (setDomains S R' hR' Ω' h0 h1 h2 h3 h4)} {ρ : StepRadii} {𝓡 : Set (Root (setDomains S R' hR' Ω' h0 h1 h2 h3 h4) N)} (hρ : ρ.IsValid N S.L) {τ : ℕ → ℝ} {s : PairSize}
    {P : PairData (setDomains S R' hR' Ω' h0 h1 h2 h3 h4) N} {F : BaseForms N (setDomains S R' hR' Ω' h0 h1 h2 h3 h4)} (hP : (P, F) ∈ formedSet Q ρ 𝓡 s) {Yt Ys : Set (Tor (ellT S.L S.mT))}
    {t₀ ν₁ γ₀ : ℝ} {Y W : Finset (Site (SequenceAverages.N0 S))} (hR : IsReadBy S ρ τ P.j P.Ω P.X Y W Yt Ys t₀ ν₁ γ₀) (hreg : IsRegularIn hG S τ P.j P.Ω Yt P.U) :
    ∃ K ψ p, IsStepArg hG S Yt Ys Q.βd t₀ (2 * ν₁) γ₀ P.U (edgeA S P.X F.A) K ψ p := by
  have hE := ExplicitConditions.of_setDomains hP.2
  have hd : ∀ l ≤ P.j, ρ.factor s P.j l ≤ 1 := fun l hl => (hρ.factor_mem s hl).2
  have hCJ : 0 ≤ ρ.CJ := by linarith only [hρ.one_le_CJ]
  exact ⟨_, _, _, IsStepArg.of_explicit (hG := hG) (Yt := Yt) (Ys := Ys) (t := t₀) (ν₁ := ν₁) (γ₀ := γ₀) (ExplicitConditions.edge (S := S) hR.le hE (V := P.U) (fun _ _ _ => rfl) hE.real_mem)
    (fun μ x hx => ite_eq_right hx) hR.layer hreg hR.regular (fun l hl => (mul_le_of_le_one_left (hρ.ρ₁_nonneg l) (hd l hl)).trans (hR.radius₁ l hl))
    ((div_nonneg (hρ.ρ₀_nonneg 0) hCJ).trans (hR.second 0 (Nat.zero_le _)))
    (fun l hl => (mul_le_of_le_one_left (div_nonneg (hρ.ρ₀_nonneg l) hCJ) (hd l hl)).trans (hR.second l hl)) hR.subset ((hρ.ρ₁_nonneg 0).trans (hR.radius₁ 0 (Nat.zero_le _)))⟩

/-- **The real point of a joined pair** (Core, `lem:real-point`): the family which joins the pair to real pairs has a real pair with the same gauge field at the parameter `0`. Its move by the
zero form is a real point for a domain which contains the moved pairs over the real pairs with this gauge field. -/
theorem MovePair.realPoint {S : SeqDom} {n j : ℕ} {hG : G.LieInput} {Q : PairSetting hG S} {ρ : StepRadii} {𝓡 : Set (Root S N)} {P : PairData S N} {Ω : ℕ → Set (Tor (ellT S.L S.mT))}
    {X Xd Zs : Set (Tor (ellT S.L S.mT))} {ts E : ℝ} (R : MovePair Q ρ 𝓡 P n j Ω X Xd ts E) (hE : E ≤ 1 / 2) (hts : 0 < ts) {Y : Finset (Site (SequenceAverages.N0 S))}
    {Dom : Set (PairOn N Y × (Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ) × (Fin j → Form1 N (SequenceAverages.N0 S)))}
    {r₀ : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ} {h₀ : Fin j → Form1 N (SequenceAverages.N0 S)}
    (hcont : ∀ P₀ : PairData S N, P₀.U = P.U → PairData.IsJoined Q ρ 𝓡 .strict (P₀.move hG j Ω X 0 0) → (P₀.move hG j Ω X 0 0).HasRoom Q ρ n (ρ.θ * ρ.β / 8) Zs →
      (pairRestrict Y ((P₀.move hG j Ω X 0 0).Ub, (P₀.move hG j Ω X 0 0).J), r₀, h₀) ∈ Dom) : BoundaryRead.RealPoint Q ρ 𝓡 j Ω X Y P.U Dom := by
  obtain ⟨F, Pz, Fz, -, -, e, -, hr, h𝔓⟩ := R.pair
  obtain ⟨e1, e2, e3, e4⟩ := e 0
  have h0 : (Pz 0, Fz 0) ∈ formedSet Q ρ 𝓡 .large := by
    have h1 := h𝔓 0 ⟨by norm_num, by norm_num⟩
    rwa [Complex.ofReal_zero, zero_mul] at h1
  obtain ⟨hr1, hr2⟩ : (Pz 0).IsReal G ∧ FormsReal G P.X (Fz 0) := by
    have h1 := hr.self_of_nhds
    rwa [Complex.ofReal_zero] at h1
  have hJ : PairData.IsJoined Q ρ 𝓡 .large (Pz 0) := ⟨Fz 0, JoinedToReal.of_real h0 hr1 (by rw [show (Pz 0, Fz 0).1.X = P.X from e3]; exact hr2)⟩
  have R₀ : MovePair Q ρ 𝓡 (Pz 0) n j Ω X Xd ts E := {
    complexified := R.complexified
    L_le := R.L_le
    M_le := R.M_le
    valid := R.valid
    n_lt := R.n_lt
    j_le := R.j_le
    pair := hJ
    separated := ⟨by rw [e2]; exact R.separated.zero, by rw [e1, e2]; exact R.separated.sep⟩
    scale := e1.trans R.scale
    zero := R.zero
    anti := R.anti
    sequence := by rw [e2]; exact R.sequence
    domain := by rw [e3]; exact R.domain
    blocks_subset := R.blocks_subset
    gauges := by rw [e4]; exact R.gauges
    ts_le_radius := R.ts_le_radius
    E_pos := R.E_pos }
  have hz : ∀ ν x, (0 : Form1 N (SequenceAverages.N0 S)) ν x ∈ G.lieC := fun _ _ => (G.lieCSubmodule hG).zero_mem
  have hc : cutForm (bondsSet S Xd) (0 : Form1 N (SequenceAverages.N0 S)) = 0 := by
    funext μ x
    simp [cutForm]
  have hF : ∀ Z' : Set (Tor (ellT S.L S.mT)), FieldBounds S Z' n (Pz 0).U Q.βd 0 (0 : Form1 N (SequenceAverages.N0 S)) := fun Z' => FieldBounds.zero_form S Z' n _ Q.βd
  have k1 := R₀.joined hz hts.le (hF Xd)
  have k2 := R₀.hasRoom (Zs := Zs) hE hz hts ((hF Zs).mono_h (zero_mul E).ge) le_rfl
  rw [hc] at k1 k2
  have hU : ∀ μ x, ((Pz 0).move hG j Ω X 0 0).Ub μ x = (Pz 0).Ub μ x := fun μ x => by
    show MovedPlaquette.move (Pz 0).Ub 0 (a0 S) μ x = _
    simp [MovedPlaquette.move, expU_zero]
  refine ⟨_, k1, rfl, rfl, rfl, e4, fun μ x => ⟨by rw [hU]; exact (hr1 μ x).1, ?_⟩, r₀, h₀, hcont _ e4 k1 k2⟩
  have hJ' : ((Pz 0).move hG j Ω X 0 0).J = (Pz 0).J := by
    rw [PairData.move_J_eq (Pz 0) (hG := hG) (add_sub_cancel (CoreLean.current (aC S) hG (Pz 0).Ub) _).symm 0]
    have e5 : expMul (aC S) (0 : Form1 N (SequenceAverages.N0 S)) (Pz 0).Ub = (Pz 0).Ub := by
      funext μ x
      simp [expMul, expU_zero]
    rw [e5, add_sub_cancel]
  rw [hJ']
  exact (hr1 μ x).2

variable [CompactSpace G.carrier] {C : CubeSystem} {n : ℕ} {R₀ R₁ : ℕ} [NeZero R₀] [NeZero R₁]

namespace CoreTerm

variable {t : CoreTerm C G n} {c : DensityConstants C G} {D : DomainSeq C.toScales C.eM C.eM_le_mT R₀} {D₀ : DomainSeq C.toScales C.eM C.eM_le_mT R₁} {hn1 : n + 1 ≤ C.k}
  {Dc : DensityCouplings N C} {Sp : DensitySpaces N C} {lam : ℝ} {Ωb : ℕ → Finset (Site (SequenceAverages.N0 D.toSeqDom))}
  {i : FinerIdx (S := D.toSeqDom) (Nat.le_of_succ_le hn1) ⊕ {r // r ∈ t.label.relics}}
  {hL : 15 ≤ C.L} {hR : 11 ≤ C.R (n + 1)} {hΩ : DistGE (8 * (C.M * C.R (n + 1) * C.L ^ (n + 1))) (D.Ω (n + 1)) (t.label.Z n)}

/-- The set of an old term with links lies in every union of cells which contains the sites of its blocks. -/
theorem IsDensityTerm.bdTerm_dom_subset (h : t.IsDensityTerm c Dc Sp) (hi : i ∈ TermAction.bdSet t.label D (Nat.le_of_succ_le hn1)) {Xn : Finset (Site C.size)}
    (hs : ∀ x : Site C.size, (x.cast D.size_eq_N0 : Site (SequenceAverages.N0 D.toSeqDom)) ∈ blockSet (oldSeq D.toSeqDom n) (t.oldTerm c D (Nat.le_of_succ_le hn1) lam Ωb i).𝔅 → x ∈ Xn) :
    (h.bdTerm hn1 hL hR hΩ i).dom ⊆ C.toScales.toTorus Xn := by
  rw [h.bdTerm_eq hi]
  refine Scales.toTorus_mono (fun x hx => hs x ?_)
  change x ∈ D.blockHull n ((h.termData hn1 hi).supp ∩ t.label.support) at hx
  rw [h.termData_supp hi] at hx
  obtain ⟨y, hy, p, hp, hxp⟩ := DomainSeq.exists_block_of_mem_blockHull hx
  have hp' : p ∈ (t.oldTerm c D (Nat.le_of_succ_le hn1) lam Ωb i).𝔅 := ⟨_, (mem_oldTerm_support (c := c) (lam := lam) (Ωb := Ωb) y).2 (Finset.mem_inter.1 hy), hp⟩
  exact mem_blockSet hp' hxp

/-- The part of the set of an old term near the region of the large fields. -/
theorem IsDensityTerm.bdTerm_inner_subset (h : t.IsDensityTerm c Dc Sp) (hi : i ∈ TermAction.bdSet t.label D (Nat.le_of_succ_le hn1)) :
    (h.bdTerm hn1 hL hR hΩ i).inner ⊆ (h.bdTerm hn1 hL hR hΩ i).dom := by
  rw [h.bdTerm_eq hi]
  exact Scales.toTorus_mono (Finset.filter_subset _ _)

/-- The support of an old term lies in the set of the term with links. -/
theorem IsDensityTerm.support_subset_bdTerm_dom (h : t.IsDensityTerm c Dc Sp) (hi : i ∈ TermAction.bdSet t.label D (Nat.le_of_succ_le hn1)) :
    C.toScales.toTorus (t.oldSupport D (Nat.le_of_succ_le hn1) i ∩ t.label.support) ⊆ (h.bdTerm hn1 hL hR hΩ i).dom := by
  rw [h.bdTerm_eq hi]
  refine Scales.toTorus_mono (fun x hx => ?_)
  change x ∈ D.blockHull n ((h.termData hn1 hi).supp ∩ t.label.support)
  rw [h.termData_supp hi]
  exact Finset.mem_filter.2 ⟨Finset.mem_univ _, x, hx, rfl⟩

/-- **The clause on the domain of an old term** for the layers `Ωb` of a later label and the margin `lam`, in the form of `IsDefinedOnMoves.of_layers`: the domain of the term contains the pairs on
`X^♮ ∩ W` which arise by a move and are joined to real pairs, with room near the anchors and a gauge field which is regular on the margin. -/
def IsDefinedOver (t : CoreTerm C G n) (c : DensityConstants C G) (D : DomainSeq C.toScales C.eM C.eM_le_mT R₀) (hn : n ≤ D.toSeqDom.k) {hG : G.LieInput} (Q : PairSetting hG D₀.toSeqDom)
    (ρ : StepRadii) (𝓡 : Set (Root D₀.toSeqDom N)) (Da : ℕ) (θmv τ : ℕ → ℝ) (lam : ℝ) (Ωb : ℕ → Finset (Site (SequenceAverages.N0 D.toSeqDom)))
    (i : FinerIdx (S := D.toSeqDom) hn ⊕ {r // r ∈ t.label.relics}) (fl : ScaleForms N (SequenceAverages.N0 D.toSeqDom)) (p : t.Pending) : Prop :=
  ∀ (P : PairData D₀.toSeqDom N) {Zs : Set (Tor (ellT D.toSeqDom.L D.toSeqDom.mT))},
        (∀ q ∈ t.oldRegions D hn i, anchorSites D Da q ∩ C.toScales.toTorus (t.oldSupport D hn i ∩ t.label.support) ⊆ Zs) →
        ∀ 𝔄 : Form1 N (SequenceAverages.N0 D.toSeqDom),
        PairData.IsJoined Q ρ 𝓡 .strict (P.move hG (t.oldTerm c D hn lam Ωb i).j D.toSeqDom.Ω
          (C.toScales.toTorus (t.oldSupport D hn i ∩ t.label.support)) 𝔄 0) →
        (P.move hG (t.oldTerm c D hn lam Ωb i).j D.toSeqDom.Ω (C.toScales.toTorus (t.oldSupport D hn i ∩ t.label.support)) 𝔄 0).HasRoom Q ρ n
          (ρ.θ * ρ.β / 8) Zs →
        (∀ q : {q // q ∈ t.oldRegions D hn i}, AnchorMove D₀.toSeqDom q.1.1 (C.toScales.toTorus (t.oldSupport D hn i ∩ t.label.support))
          (anchorSites D Da q.1) P.U 𝔄 (θmv q.1.1 * 4⁻¹ ^ (n - q.1.1))) →
        IsRegularIn hG D₀.toSeqDom τ (t.oldTerm c D hn lam Ωb i).j D.toSeqDom.Ω (t.marginZone D hn i) P.U →
        ∀ (r : Site (SequenceAverages.N0 (oldSeq D.toSeqDom n)) → (Matrix (Fin N) (Fin N) ℂ)ˣ)
          (h' : Fin (t.oldTerm c D hn lam Ωb i).j → Form1 N (SequenceAverages.N0 (oldSeq D.toSeqDom n))),
          IsRotation G Ωb ⟨c.rotationRadius, lam, c.boundaryFieldRadius⟩ (t.oldTerm c D hn lam Ωb i).j
            ((t.oldTerm c D hn lam Ωb i).B.support (t.oldTerm c D hn lam Ωb i).X) r →
          (∀ q : {q // q ∈ t.oldRegions D hn i}, ∀ y ∈ t.oldAnchors D q.1,
            AnchorBound (r y) (lam * (C.anchorConst * c.collection.ρ₂ q.1.1) * 2⁻¹ ^ ((t.oldTerm c D hn lam Ωb i).j - q.1.1))) →
          IsBoundaryField G ⟨c.rotationRadius, lam, c.boundaryFieldRadius⟩ (t.oldTerm c D hn lam Ωb i).j
            ((t.oldTerm c D hn lam Ωb i).geo.boundaryBondsIn (t.oldTerm c D hn lam Ωb i).Sd
              ((t.oldTerm c D hn lam Ωb i).B.support (t.oldTerm c D hn lam Ωb i).X)) h' →
          (pairRestrict ((t.oldTerm c D hn lam Ωb i).B.support (t.oldTerm c D hn lam Ωb i).X)
            ((P.move hG (t.oldTerm c D hn lam Ωb i).j D.toSeqDom.Ω (C.toScales.toTorus (t.oldSupport D hn i ∩ t.label.support)) 𝔄 0).Ub,
              (P.move hG (t.oldTerm c D hn lam Ωb i).j D.toSeqDom.Ω (C.toScales.toTorus (t.oldSupport D hn i ∩ t.label.support)) 𝔄 0).J), r, h') ∈
            (t.oldTerm c D hn lam Ωb i).B.domain (t.oldTerm c D hn lam Ωb i).X fl p

/-- **The pair which a step moves over an old term** (`MovePair`): a joined pair `P` of the scale `n + 1` with the domains `Ω_l`, `l ≤ n`, of the label, whose domain contains the blocks
of the term, and whose gauge field has the gauges (E2) over the term. -/
theorem IsDensityTerm.movePair (h : t.IsDensityTerm c Dc Sp) (hi : i ∈ TermAction.bdSet t.label D (Nat.le_of_succ_le hn1)) (hle : G.carrier ≤ G.complexified) (h28 : 28 ≤ C.L) (hM1 : 1 ≤ C.eM)
    {hG : G.LieInput} {Q : PairSetting hG D₀.toSeqDom} {ρ : StepRadii} {𝓡 : Set (Root D₀.toSeqDom N)} (hρ : ρ.IsValid N C.L) {ts E : ℝ} (hts : ts ≤ ρ.ρ₂ n) (hE : 0 < E)
    {P : PairData D₀.toSeqDom N} (hP : PairData.IsJoined Q ρ 𝓡 .large P) (hsep : P.IsSeparated) (hPj : P.j = n + 1)
    (hPΩ : ∀ l ≤ n, P.Ω l = D.toSeqDom.Ω l) {Xn : Finset (Site C.size)} (hPX : P.X = C.toScales.toTorus Xn)
    (hsites : ∀ x : Site C.size, (x.cast D.size_eq_N0 : Site (SequenceAverages.N0 D.toSeqDom)) ∈
      blockSet (oldSeq D.toSeqDom n) (t.oldTerm c D (Nat.le_of_succ_le hn1) lam Ωb i).𝔅 → x ∈ Xn)
    (hg : LayerGauges D₀.toSeqDom G Q.Br D.toSeqDom.Ω (t.action.bdIdx t.label D (Nat.le_of_succ_le hn1) i).1
      (C.toScales.toTorus (t.oldSupport D (Nat.le_of_succ_le hn1) i ∩ t.label.support)) (fun l => ρ.θ * ρ.ρ₀ l) P.U) :
    MovePair Q ρ 𝓡 P n (t.oldTerm c D (Nat.le_of_succ_le hn1) lam Ωb i).j D.toSeqDom.Ω (C.toScales.toTorus (t.oldSupport D (Nat.le_of_succ_le hn1) i ∩ t.label.support))
      (h.bdTerm hn1 hL hR hΩ i).dom ts E where
  complexified := hle
  L_le := h28
  M_le := hM1
  valid := hρ
  n_lt := hn1
  j_le := Nat.lt_succ_iff.1 (t.action.bdIdx t.label D (Nat.le_of_succ_le hn1) i).1.2
  pair := hP
  separated := hsep
  scale := hPj
  zero := D.toSeqDom.Ω_zero
  anti l _ := D.toSeqDom.Ω_succ l
  sequence l hl := (hPΩ l (hl.trans (Nat.lt_succ_iff.1 (t.action.bdIdx t.label D (Nat.le_of_succ_le hn1) i).1.2))).ge
  domain := by
    rw [hPX]
    exact (h.support_subset_bdTerm_dom (hn1 := hn1) (hL := hL) (hR := hR) (hΩ := hΩ) hi).trans (h.bdTerm_dom_subset (hn1 := hn1) hi hsites)
  blocks_subset := h.support_subset_bdTerm_dom (hn1 := hn1) hi
  gauges := hg
  ts_le_radius := hts
  E_pos := hE

/-- **An old boundary or relic term is defined near the representatives of a joined pair** `P` of the scale `n + 1` (`IsGoodAt`), at the forms with numbers less than `t_*`. -/
theorem IsDensityTerm.oldTerm_isGoodAt (h : t.IsDensityTerm c Dc Sp) (hM : (C.L + 9) * C.M₂ ≤ C.M) (hT : oldSeq D.toSeqDom n = t.label.toDomainSeq.toSeqDom)
    (hi : i ∈ TermAction.bdSet t.label D (Nat.le_of_succ_le hn1)) (hΩb : ∀ l ≤ n + 1, ∀ x : Site C.size, x.cast D.size_eq_N0 ∈ Ωb l ↔ x ∈ D.Ω l) (hlam : lam = 7 / 8 ∨ lam = 1)
    (hsh : (t.oldTerm c D (Nat.le_of_succ_le hn1) lam Ωb i).B.HasShapeAt G (t.oldTerm c D (Nat.le_of_succ_le hn1) lam Ωb i).X Ωb ⟨c.rotationRadius, lam, c.boundaryFieldRadius⟩
      (t.oldTerm c D (Nat.le_of_succ_le hn1) lam Ωb i).geo (t.oldTerm c D (Nat.le_of_succ_le hn1) lam Ωb i).Sd (t.oldTerm c D (Nat.le_of_succ_le hn1) lam Ωb i).ad
      (t.oldTerm c D (Nat.le_of_succ_le hn1) lam Ωb i).An)
    -- the numbers of the moves
    {c₀ C₀ ts E : ℝ} {θmv τ : ℕ → ℝ} (Pn : StepMoveNums c n c₀ C₀ ts E θmv) {Da : ℕ} (hDa : (Da + 3) * C.L ^ n ≤ 3 * Label.reach C n)
    {h₀ : ℕ} (K : MoveConst G h₀ c₀ C₀) (hSq : MoveSeq h₀ (oldSeq D.toSeqDom n)) (hle : G.carrier ≤ G.complexified) (hbig : 2 * (C.L ^ n + 2) < SequenceAverages.N0 D.toSeqDom)
    (h28 : 28 ≤ C.L) (hM1 : 1 ≤ C.eM) {hG : G.LieInput} {Q : PairSetting hG D₀.toSeqDom} {ρ : StepRadii} {𝓡 : Set (Root D₀.toSeqDom N)} (hρ : ρ.IsValid N C.L) (hts2 : ts ≤ ρ.ρ₂ n)
    -- the clause on the domain of the term
    {fl : ScaleForms N (SequenceAverages.N0 D.toSeqDom)} {p : t.Pending}
    (hcont : t.IsDefinedOver c D (Nat.le_of_succ_le hn1) Q ρ 𝓡 Da θmv τ lam Ωb i fl p)
    -- the pair
    {P : PairData D₀.toSeqDom N} {F : BaseForms N D₀.toSeqDom} (hP : JoinedToReal G (formedSet Q ρ 𝓡 .large) (P, F)) (hsep : P.IsSeparated) (hPj : P.j = n + 1)
    (hPΩ : ∀ l ≤ n, P.Ω l = D.toSeqDom.Ω l) {Xn : Finset (Site C.size)} (hPX : P.X = C.toScales.toTorus Xn)
    (hsites : ∀ x : Site C.size, (x.cast D.size_eq_N0 : Site (SequenceAverages.N0 D.toSeqDom)) ∈
      blockSet (oldSeq D.toSeqDom n) (t.oldTerm c D (Nat.le_of_succ_le hn1) lam Ωb i).𝔅 → x ∈ Xn)
    (hg : LayerGauges D.toSeqDom G Q.Br D.toSeqDom.Ω (t.action.bdIdx t.label D (Nat.le_of_succ_le hn1) i).1
      (C.toScales.toTorus (t.oldSupport D (Nat.le_of_succ_le hn1) i ∩ t.label.support)) (fun l => ρ.θ * ρ.ρ₀ l) P.U)
    (hreg : IsRegularIn hG D₀.toSeqDom τ (t.oldTerm c D (Nat.le_of_succ_le hn1) lam Ωb i).j D.toSeqDom.Ω (t.marginZone D (Nat.le_of_succ_le hn1) i) P.U)
    {Yt Ys : Set (Tor (ellT D.toSeqDom.L D.toSeqDom.mT))} {t₀ ν₁ γ₀ : ℝ} {Y W : Finset (Site (SequenceAverages.N0 D.toSeqDom))}
    (hRd : IsReadBy D.toSeqDom ρ τ P.j P.Ω P.X Y W Yt Ys t₀ ν₁ γ₀) (hregt : IsRegularIn hG D.toSeqDom τ P.j P.Ω Yt P.U)
    (ht₀ : 0 ≤ t₀) (htc : (C.L : ℝ) ^ 2 * t₀ ≤ c₀) (hνc : 2 * ν₁ < c₀) (hRM : 2 * (C.L : ℝ) ≤ (((oldSeq D.toSeqDom n).R * C.L ^ C.eM : ℕ) : ℝ))
    (hYs : C.toScales.toTorus Xn ⊆ Ys) (hYsYt : Ys ⊆ Yt)
    (hYt : ∀ q ∈ (t.oldTerm c D (Nat.le_of_succ_le hn1) lam Ωb i).𝔅, 1 ≤ q.val.1 → ∀ x : Site (SequenceAverages.N0 D.toSeqDom), D.toSeqDom.ef x ∈ (oldSeq D.toSeqDom n).Ω (q.val.1 - 1) →
      dist (D.toSeqDom.ef x) q.val.2 ≤ 2 * sp D.toSeqDom.L D.toSeqDom.k q.val.1 → D.toSeqDom.ef x ∈ Yt)
    -- the sets of the arguments
    {D₁ An : Finset (Site (SequenceAverages.N0 D.toSeqDom))} {Rb : Fin (n + 1) → Set (Fin 4 × Site (SequenceAverages.N0 D.toSeqDom))}
    {Sb : ℕ → Set (Fin 4 × Site (SequenceAverages.N0 D.toSeqDom))} {ad : Set (Site (SequenceAverages.N0 D.toSeqDom) → (Matrix (Fin N) (Fin N) ℂ)ˣ)}
    {hj : (t.oldTerm c D (Nat.le_of_succ_le hn1) lam Ωb i).j ≤ n + 1} (hin : (t.oldTerm c D (Nat.le_of_succ_le hn1) lam Ωb i).IsInside hj (Y ∩ W) D₁ Rb An) (hRb : ∀ l, Rb l ⊆ Sb (l + 1))
    (hadr : ∀ r ∈ ad, ∀ q ∈ t.oldRegions D (Nat.le_of_succ_le hn1) i, ∀ y ∈ t.oldAnchors D q,
      AnchorBound (r y) (4 / 7 * (lam * (C.anchorConst * c.collection.ρ₂ q.1) * 2⁻¹ ^ ((t.oldTerm c D (Nat.le_of_succ_le hn1) lam Ωb i).j - q.1))))
    {lam' : ℝ} (hlam' : lam' ≤ 1) {ts' : ℝ} (hts' : ts' < ts) :
    IsGoodAt (S := D.toSeqDom) (R' := D₀.toSeqDom.R) (hR' := D₀.toSeqDom.one_le_R) (Ω' := D₀.toSeqDom.Ω) (h0 := D₀.toSeqDom.Ω_zero) (h1 := D₀.toSeqDom.Ω_succ) (h2 := D₀.toSeqDom.Ω_top)
      (h3 := D₀.toSeqDom.cubes) (h4 := D₀.toSeqDom.sep) Q {x | (t.oldTerm c D (Nat.le_of_succ_le hn1) lam Ωb i).IsRead hG hj c₀ t₀ fl p (h.bdTerm hn1 hL hR hΩ i).dom (h.bdTerm hn1 hL hR hΩ i).inner Q.βd ts' E x} Y W Rb Yt Ys t₀ ν₁ γ₀
      Ωb ⟨c.rotationRadius, lam', c.boundaryFieldRadius⟩ Sb ad P F := by
  -- the pair and its bounds
  have hE := ExplicitConditions.of_setDomains (S := D.toSeqDom) (R' := D₀.toSeqDom.R) (hR' := D₀.toSeqDom.one_le_R) (Ω' := D₀.toSeqDom.Ω) (h0 := D₀.toSeqDom.Ω_zero) (h1 := D₀.toSeqDom.Ω_succ)
    (h2 := D₀.toSeqDom.Ω_top) (h3 := D₀.toSeqDom.cubes) (h4 := D₀.toSeqDom.sep) hP.mem.2
  have M := h.movePair (hn1 := hn1) (hL := hL) (hR := hR) (hΩ := hΩ) (c := c) (lam := lam) (Ωb := Ωb) hi hle h28 hM1 (Q := Q) hρ hts2 Pn.E_pos ⟨F, hP⟩ hsep hPj hPΩ hPX hsites ⟨hg.box_class, hg.box_top⟩
  obtain ⟨K₁, ψ₁, p₁, hArg⟩ := isStepArg_of_formed (S := D.toSeqDom) (R' := D₀.toSeqDom.R) (hR' := D₀.toSeqDom.one_le_R) (Ω' := D₀.toSeqDom.Ω) (h0 := D₀.toSeqDom.Ω_zero) (h1 := D₀.toSeqDom.Ω_succ)
    (h2 := D₀.toSeqDom.Ω_top) (h3 := D₀.toSeqDom.cubes) (h4 := D₀.toSeqDom.sep) (Q := Q) hρ hP.mem hRd hregt
  have Hi := h.oldTerm_inStep (hn1 := hn1) hM hT (hL := hL) (hR := hR) (hΩ := hΩ) hi hΩb hlam hsh Pn hDa
  obtain ⟨𝒟, 𝔘, adm, anchors, hB, hO, hX, -, -, had⟩ := hsh.shape
  -- the sites of the blocks
  have hblk : ∀ y ∈ blockSet (oldSeq D.toSeqDom n) (t.oldTerm c D (Nat.le_of_succ_le hn1) lam Ωb i).𝔅, D.toSeqDom.ef y ∈ C.toScales.toTorus Xn := fun y hy => by
    obtain ⟨y, rfl⟩ := exists_cast_eq D y
    rw [DomainSeq.ef_cast_eq_emb]
    exact Scales.emb_mem_toTorus.2 (hsites y hy)
  have hdom : (h.bdTerm hn1 hL hR hΩ i).dom ⊆ P.X := by rw [hPX]; exact h.bdTerm_dom_subset (hn1 := hn1) hi hsites
  have hmove : ∀ {U : Config N (SequenceAverages.N0 D.toSeqDom)} {A p : Form1 N (SequenceAverages.N0 D.toSeqDom)} {K : Form2 N (SequenceAverages.N0 D.toSeqDom)}
      {ψ : Form0 N (SequenceAverages.N0 D.toSeqDom)}, IsStepArg hG D.toSeqDom Yt Ys Q.βd t₀ (2 * ν₁) γ₀ U A K ψ p → (∀ μ x, U μ x ∈ G.carrier) → (∀ μ x, A μ x ∈ G.lieC) →
      SmallMove G (oldSeq D.toSeqDom n) c₀ U A 0 t₀ (t.oldTerm c D (Nat.le_of_succ_le hn1) lam Ωb i).𝔅 ∧ ∀ μ y, y ∈ blockSet (oldSeq D.toSeqDom n) (t.oldTerm c D (Nat.le_of_succ_le hn1) lam Ωb i).𝔅 →
        y + unit _ μ ∈ blockSet (oldSeq D.toSeqDom n) (t.oldTerm c D (Nat.le_of_succ_le hn1) lam Ωb i).𝔅 → vectorBlockSpacing (oldSeq D.toSeqDom n) y * ‖A μ y‖ < c₀ :=
    fun hs hU hA => hs.smallMove hRM ht₀ htc hνc K.c_pos.le hU hA hYt fun x hx => hYs (hblk x hx)
  have hA : ∀ μ x, edgeA D.toSeqDom P.X F.A μ x ∈ G.lieC := fun μ x => by
    unfold edgeA
    split_ifs with hx
    · exact hE.form_mem μ x hx
    · exact (G.lieCSubmodule hG).zero_mem
  refine OldTerm.isGoodAt (S := D.toSeqDom) (R' := D₀.toSeqDom.R) (hR' := D₀.toSeqDom.one_le_R) (Ω' := D₀.toSeqDom.Ω) (h0 := D₀.toSeqDom.Ω_zero) (h1 := D₀.toSeqDom.Ω_succ)
    (h2 := D₀.toSeqDom.Ω_top) (h3 := D₀.toSeqDom.cubes) (h4 := D₀.toSeqDom.sep) (Q := Q) Hi K hSq hle (Nat.le_of_succ_le hn1) hbig hB hX had hsh.interiorLocal hsh.anchors_subset hO hE M ?_ hin.support
    (fun y hy => hPX ▸ hblk y hy) hdom ((h.bdTerm_inner_subset (hn1 := hn1) hi).trans hdom) hin.bonds hRb (hmove hArg hE.real_mem hA).1 (fun l μ y hy => ?_)
    (fun x hb hl hst => hmove hst hb.U_mem hl.1) (fun r hr q => hadr r hr q.1 q.2) hlam' hts'
  · -- the clause on the domain of the term
    intro 𝔄 hJ hroom ham r' h' hr' hra hh'
    refine hcont P (fun q hq z hz => ?_) 𝔄 hJ hroom ham hreg r' h' hr' hra hh'
    refine h.mem_inner_of_near_anchorSites (hn1 := hn1) hi hDa (mem_oldRegions_relics (hn1 := hn1) (c := c) (lam := lam) (Ωb := Ωb) hq).1 hz.1 hz.2 ?_
    rw [dist_self]
    exact mul_nonneg zero_le_two (a0_pos _).le
  · -- the two blocks of a bond of the boundary field
    obtain ⟨-, q₁, q₂, hb, m1, m2, hz⟩ := h.oldTerm_bondBlocks (hn1 := hn1) hM hT (hL := hL) (hR := hR) (hΩ := hΩ) hi l.2 hy
    refine ⟨q₁, q₂, hb.move ht₀ m1 m2 (Z := RetainedSmallField.fineSet D.toSeqDom Yt) (fun x hx => hYsYt (hYs (hblk x (hx.elim (mem_blockSet m1) (mem_blockSet m2))))) fun ν₁ ν₂ x hν hx => ?_,
      fun ν z _ h1 h2 => ?_⟩
    · refine (hArg.plaq ν₁ ν₂ x hν (plaqIn_mono D.toSeqDom inter_subset_left hx)).trans (mul_le_mul_of_nonneg_left ?_ ht₀)
      have k2 : sp D.toSeqDom.L D.toSeqDom.k l ≤ vectorBlockSpacing D.toSeqDom x := (sp_le_vectorBlockSpacing (T := oldSeq D.toSeqDom n) hx.1.2).trans (vectorBlockSpacing_oldSeq_le D.toSeqDom n x)
      have k3 : 0 < sp D.toSeqDom.L D.toSeqDom.k l := Lattices.sp_pos D.toSeqDom.Lpos _
      have k4 := (a0_pos D.toSeqDom).le
      exact pow_le_pow_left₀ (div_nonneg k4 (k3.le.trans k2)) (div_le_div_of_nonneg_left k4 k3 k2) 2
    · have key : ∀ w ∈ twoBlocks (oldSeq D.toSeqDom n) q₁ q₂, w ∈ RetainedSmallField.fineSet D.toSeqDom (h.bdTerm hn1 hL hR hΩ i).inner := fun w hw => by
        obtain ⟨w, rfl⟩ := exists_cast_eq D w
        exact (hz w hw).2
      exact ⟨key z h1, key _ h2⟩

/-- **The real point over an old term**: a real pair with the gauge field of the joined pair lies in the domain of the term, with the trivial rotation and the zero boundary field. -/
theorem IsDensityTerm.oldTerm_realPoint (h : t.IsDensityTerm c Dc Sp) (hi : i ∈ TermAction.bdSet t.label D (Nat.le_of_succ_le hn1)) (hlam : lam = 7 / 8 ∨ lam = 1)
    {rb : BoundaryRadii} (hrb : rb = ⟨c.rotationRadius, lam, c.boundaryFieldRadius⟩) (hv : rb.IsValid (t.oldTerm c D (Nat.le_of_succ_le hn1) lam Ωb i).j)
    {c₀ C₀ ts E : ℝ} {θmv τ : ℕ → ℝ} (Pn : StepMoveNums c n c₀ C₀ ts E θmv) (hts : 0 < ts) {Da : ℕ} (hDa : (Da + 3) * C.L ^ n ≤ 3 * Label.reach C n)
    {hG : G.LieInput} {Q : PairSetting hG D₀.toSeqDom} {ρ : StepRadii} {𝓡 : Set (Root D₀.toSeqDom N)} {fl : ScaleForms N (SequenceAverages.N0 D.toSeqDom)} {p : t.Pending}
    (hcont : t.IsDefinedOver c D (Nat.le_of_succ_le hn1) Q ρ 𝓡 Da θmv τ lam Ωb i fl p) {P : PairData D₀.toSeqDom N}
    (M : MovePair Q ρ 𝓡 P n (t.oldTerm c D (Nat.le_of_succ_le hn1) lam Ωb i).j D.toSeqDom.Ω (C.toScales.toTorus (t.oldSupport D (Nat.le_of_succ_le hn1) i ∩ t.label.support))
      (h.bdTerm hn1 hL hR hΩ i).dom ts E)
    (hreg : IsRegularIn hG D₀.toSeqDom τ (t.oldTerm c D (Nat.le_of_succ_le hn1) lam Ωb i).j D.toSeqDom.Ω (t.marginZone D (Nat.le_of_succ_le hn1) i) P.U) :
    BoundaryRead.RealPoint Q ρ 𝓡 (t.oldTerm c D (Nat.le_of_succ_le hn1) lam Ωb i).j D.toSeqDom.Ω (C.toScales.toTorus (t.oldSupport D (Nat.le_of_succ_le hn1) i ∩ t.label.support))
      ((t.oldTerm c D (Nat.le_of_succ_le hn1) lam Ωb i).B.support (t.oldTerm c D (Nat.le_of_succ_le hn1) lam Ωb i).X) P.U
      ((t.oldTerm c D (Nat.le_of_succ_le hn1) lam Ωb i).B.domain (t.oldTerm c D (Nat.le_of_succ_le hn1) lam Ωb i).X fl p) := by
  have hz : (0 : Matrix (Fin N) (Fin N) ℂ) ∈ G.lieC := (G.lieCSubmodule hG).zero_mem
  have hlam0 : 0 ≤ lam := by rcases hlam with rfl | rfl <;> norm_num
  subst hrb
  refine MovePair.realPoint (S := D₀.toSeqDom) (Q := Q) (ρ := ρ) (𝓡 := 𝓡) (P := P) (Xd := (h.bdTerm hn1 hL hR hΩ i).dom) (Zs := (h.bdTerm hn1 hL hR hΩ i).inner) (ts := ts) (E := E) M Pn.E_le_half hts
    (r₀ := fun _ => 1) (h₀ := fun _ _ _ => 0) fun P₀ hU hJ hroom => ?_
  refine hcont P₀ (fun q hq z hz => ?_) 0 hJ hroom (fun q => ?_) (hU ▸ hreg) (fun _ => 1) (fun _ _ _ => 0) (fun x _ => ⟨G.complexified.one_mem, fun l l1 l2 _ _ => adBound_one (le_add_of_nonneg_right ?_)⟩)
    (fun q y _ => anchorBound_one ?_) fun l μ x _ => ⟨hz, ?_⟩
  · refine h.mem_inner_of_near_anchorSites (hn1 := hn1) hi hDa (mem_oldRegions_relics (hn1 := hn1) (c := c) (lam := lam) (Ωb := Ωb) hq).1 hz.1 hz.2 ?_
    rw [dist_self]
    exact mul_nonneg zero_le_two (a0_pos _).le
  · obtain ⟨m1, m2⟩ := t.label.relic_scale _ (mem_oldRegions_relics (hn1 := hn1) (c := c) (lam := lam) (Ωb := Ωb) q.2).1
    have k1 : 0 ≤ θmv q.1.1 * 4⁻¹ ^ (n - q.1.1) := by
      have k2 : 0 ≤ 8 * (ts * E) * (4 / (C.L : ℝ)) ^ (n - q.1.1) := mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg hts.le Pn.E_pos.le)) (by positivity)
      exact mul_nonneg (k2.trans (Pn.anchor_move_le _ m1 m2)) (by positivity)
    have e0 : ∀ x : Matrix (Fin N) (Fin N) ℂ, x = 0 → ‖x‖ = 0 := fun x hx => by rw [hx, norm_zero]
    refine ⟨fun μ z _ _ => ?_, fun μ ν z _ _ => ?_⟩
    · exact (mul_eq_zero_of_right _ (e0 _ rfl)).trans_le k1
    · have e1 : Transports.gradU (aC D₀.toSeqDom) P₀.U (0 : Form1 N (SequenceAverages.N0 D₀.toSeqDom)) (μ, ν) z = 0 := by simp [Transports.gradU, Dfw, Ad]
      exact ((congrArg₂ (· + ·) (mul_eq_zero_of_right _ (e0 _ rfl)) (mul_eq_zero_of_right _ (e0 _ e1))).trans (add_zero 0)).trans_le k1
  · exact mul_nonneg (mul_nonneg hlam0 (hv.rotation_mem l l1 l2).1.le) (by positivity)
  · obtain ⟨m1, m2⟩ := t.label.relic_scale _ (mem_oldRegions_relics (hn1 := hn1) (c := c) (lam := lam) (Ωb := Ωb) q.2).1
    exact mul_nonneg (mul_nonneg hlam0 (Pn.anchor_pos _ m1 m2).le) (by positivity)
  · have k1 := (hv.field_mem (l + 1) (Nat.le_add_left 1 l) l.2).1
    exact norm_zero.trans_lt (half_pos (mul_pos k1 (add_pos_of_pos_of_nonneg one_pos (mul_nonneg hlam0 (by positivity)))))

/-- **The bound of a relic term near the representatives of a joined pair**: the relic term is there within `K_b` of its value at a real point, for every `K_b` larger than the bound
`B₀𝒩` of the density, if the class of the families of the density contains the families of the constructions (`EvalFamilyIn`). -/
theorem IsDensityTerm.oldTerm_isGoodAt_isLe (h : t.IsDensityTerm c Dc Sp) {q : {r // r ∈ t.label.relics}} (hi : .inr q ∈ TermAction.bdSet t.label D (Nat.le_of_succ_le hn1))
    (hsh : (t.oldTerm c D (Nat.le_of_succ_le hn1) lam Ωb (.inr q)).B.HasShapeAt G (t.oldTerm c D (Nat.le_of_succ_le hn1) lam Ωb (.inr q)).X Ωb ⟨c.rotationRadius, lam, c.boundaryFieldRadius⟩
      (t.oldTerm c D (Nat.le_of_succ_le hn1) lam Ωb (.inr q)).geo (t.oldTerm c D (Nat.le_of_succ_le hn1) lam Ωb (.inr q)).Sd (t.oldTerm c D (Nat.le_of_succ_le hn1) lam Ωb (.inr q)).ad
      (t.oldTerm c D (Nat.le_of_succ_le hn1) lam Ωb (.inr q)).An)
    {h₀ : ℕ} {c₀ C₀ ts E : ℝ} (K : MoveConst G h₀ c₀ C₀) (hSq : MoveSeq h₀ (oldSeq D.toSeqDom n)) (hbig : 2 * (C.L ^ n + 2) < SequenceAverages.N0 D.toSeqDom)
    {hG : G.LieInput} {Q : PairSetting hG D₀.toSeqDom} {ρ : StepRadii} {𝓡 : Set (Root D₀.toSeqDom N)} {fl : ScaleForms N (SequenceAverages.N0 D.toSeqDom)} {p : t.Pending} {P : PairData D₀.toSeqDom N}
    (M : MovePair Q ρ 𝓡 P n (t.oldTerm c D (Nat.le_of_succ_le hn1) lam Ωb (.inr q)).j D.toSeqDom.Ω
      (C.toScales.toTorus (t.oldSupport D (Nat.le_of_succ_le hn1) (.inr q) ∩ t.label.support)) (h.bdTerm hn1 hL hR hΩ (.inr q)).dom ts E)
    (hreal : BoundaryRead.RealPoint Q ρ 𝓡 (t.oldTerm c D (Nat.le_of_succ_le hn1) lam Ωb (.inr q)).j D.toSeqDom.Ω
      (C.toScales.toTorus (t.oldSupport D (Nat.le_of_succ_le hn1) (.inr q) ∩ t.label.support))
      ((t.oldTerm c D (Nat.le_of_succ_le hn1) lam Ωb (.inr q)).B.support (t.oldTerm c D (Nat.le_of_succ_le hn1) lam Ωb (.inr q)).X) P.U
      ((t.oldTerm c D (Nat.le_of_succ_le hn1) lam Ωb (.inr q)).B.domain (t.oldTerm c D (Nat.le_of_succ_le hn1) lam Ωb (.inr q)).X fl p))
    {𝒜 : Set (PolydiscFamily (PairOn N ((t.oldTerm c D (Nat.le_of_succ_le hn1) lam Ωb (.inr q)).B.support (t.oldTerm c D (Nat.le_of_succ_le hn1) lam Ωb (.inr q)).X) ×
      (Site (SequenceAverages.N0 (oldSeq D.toSeqDom n)) → (Matrix (Fin N) (Fin N) ℂ)ˣ) ×
      (Fin (t.oldTerm c D (Nat.le_of_succ_le hn1) lam Ωb (.inr q)).j → Form1 N (SequenceAverages.N0 (oldSeq D.toSeqDom n)))))} {Kr Kb : ℝ}
    (hvar : (t.oldTerm c D (Nat.le_of_succ_le hn1) lam Ωb (.inr q)).B.VariesBy (t.oldTerm c D (Nat.le_of_succ_le hn1) lam Ωb (.inr q)).X 𝒜 Kr)
    (h𝒜 : ∀ φ, EvalFamilyIn Q ρ 𝓡 (t.oldTerm c D (Nat.le_of_succ_le hn1) lam Ωb (.inr q)).j D.toSeqDom.Ω
      (C.toScales.toTorus (t.oldSupport D (Nat.le_of_succ_le hn1) (.inr q) ∩ t.label.support))
      ((t.oldTerm c D (Nat.le_of_succ_le hn1) lam Ωb (.inr q)).B.support (t.oldTerm c D (Nat.le_of_succ_le hn1) lam Ωb (.inr q)).X)
      ((t.oldTerm c D (Nat.le_of_succ_le hn1) lam Ωb (.inr q)).B.domain (t.oldTerm c D (Nat.le_of_succ_le hn1) lam Ωb (.inr q)).X fl p) φ → φ ∈ 𝒜) (hK : Kr < Kb)
    {Yt Ys : Set (Tor (ellT D.toSeqDom.L D.toSeqDom.mT))} {t₀ α ν₁ γ₀ : ℝ} {F : BaseForms N D₀.toSeqDom} {Y W D₁ An : Finset (Site (SequenceAverages.N0 D.toSeqDom))}
    {Rb : Fin (n + 1) → Set (Fin 4 × Site (SequenceAverages.N0 D.toSeqDom))} {rb : BoundaryRadii}
    {Sb : ℕ → Set (Fin 4 × Site (SequenceAverages.N0 D.toSeqDom))} {ad : Set (Site (SequenceAverages.N0 D.toSeqDom) → (Matrix (Fin N) (Fin N) ℂ)ˣ)}
    {hj : (t.oldTerm c D (Nat.le_of_succ_le hn1) lam Ωb (.inr q)).j ≤ n + 1} (hin : (t.oldTerm c D (Nat.le_of_succ_le hn1) lam Ωb (.inr q)).IsInside hj (Y ∩ W) D₁ Rb An)
    (hdom : (h.bdTerm hn1 hL hR hΩ (.inr q)).dom ⊆ P.X) {ts₁ ts' : ℝ} (hts₁ : ts₁ ≤ ts) (hts' : ts' < ts₁)
    (hread : IsGoodAt (S := D.toSeqDom) (R' := D₀.toSeqDom.R) (hR' := D₀.toSeqDom.one_le_R) (Ω' := D₀.toSeqDom.Ω) (h0 := D₀.toSeqDom.Ω_zero) (h1 := D₀.toSeqDom.Ω_succ)
      (h2 := D₀.toSeqDom.Ω_top) (h3 := D₀.toSeqDom.cubes) (h4 := D₀.toSeqDom.sep) Q {x | (t.oldTerm c D (Nat.le_of_succ_le hn1) lam Ωb (.inr q)).IsRead hG hj c₀ α fl p
        (h.bdTerm hn1 hL hR hΩ (.inr q)).dom (h.bdTerm hn1 hL hR hΩ (.inr q)).inner Q.βd ts₁ E x} Y W Rb Yt Ys t₀ ν₁ γ₀ Ωb rb Sb ad P F) :
    IsGoodAt (S := D.toSeqDom) (R' := D₀.toSeqDom.R) (hR' := D₀.toSeqDom.one_le_R) (Ω' := D₀.toSeqDom.Ω) (h0 := D₀.toSeqDom.Ω_zero) (h1 := D₀.toSeqDom.Ω_succ)
      (h2 := D₀.toSeqDom.Ω_top) (h3 := D₀.toSeqDom.cubes) (h4 := D₀.toSeqDom.sep) Q {x | (t.oldTerm c D (Nat.le_of_succ_le hn1) lam Ωb (.inr q)).IsLe hG hj fl p
        (h.bdTerm hn1 hL hR hΩ (.inr q)).dom (h.bdTerm hn1 hL hR hΩ (.inr q)).inner Q.βd ts' E Kb x} Y W Rb Yt Ys t₀ ν₁ γ₀ Ωb rb Sb ad P F := by
  obtain ⟨𝒟, 𝔘, adm, anchors, hB, hO, hX, -, -, had⟩ := hsh.shape
  exact OldTerm.isGoodAt_isLe (S := D.toSeqDom) (R' := D₀.toSeqDom.R) (hR' := D₀.toSeqDom.one_le_R) (Ω' := D₀.toSeqDom.Ω) (h0 := D₀.toSeqDom.Ω_zero) (h1 := D₀.toSeqDom.Ω_succ)
    (h2 := D₀.toSeqDom.Ω_top) (h3 := D₀.toSeqDom.cubes) (h4 := D₀.toSeqDom.sep) (Q := Q) K hSq (Nat.le_of_succ_le hn1) hbig (OldTerm.isShaped_of_hasShapeAt hsh) (h.bdTerm_inner_subset (hn1 := hn1) hi) hX rfl hB
    hvar h𝒜 M hreal hin.support hdom hread hts₁ hts' hK

end CoreTerm

end CoreLean.WilsonLoop

end
