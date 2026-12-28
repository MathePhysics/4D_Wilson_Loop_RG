module

public import CoreLean.WilsonLoop.Core.JoinedRead
public import CoreLean.WilsonLoop.Core.StepArgDomain

@[expose] public section

/-!
# The old boundary terms near the representatives of the joined pairs

The domain of a new boundary term contains the joined pairs if near their representatives the terms of the earlier scales are defined (`mem_domain_of_joined`, `IsGoodAt`).
Here this is proved for the boundary and relic terms of the earlier scales.

* `IsGoodAt.inter`, `IsGoodAt.forall`: the property passes to finite intersections.
* `OldTerm.isGoodAt`: the property for the set of the arguments at which the function of an old term is defined.
-/

open Set Filter

open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedUnit Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage AxialReference WalkLocal BlockFormDirichlet PairConcrete RemainderLocal BlockPaths
  AverageHolo ParamExp WalkFamilies WalkBridge RetainedSmallField SequenceOperators RetainedAdmissiblePair

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {S : SeqDom} {i n : ℕ}

variable {R' : ℕ} {hR' : 1 ≤ R'} {Ω' : ℕ → Set (Tor (ellT S.L S.mT))} {h0 : Ω' 0 = univ} {h1 : ∀ j, Ω' (j + 1) ⊆ Ω' j} {h2 : ∀ j, S.k < j → Ω' j = ∅}
  {h3 : ∀ j, 1 ≤ j → j ≤ S.k → ∃ C : Set (Tor (ellT S.L S.mT)),
    C ⊆ Lat (ellT S.L S.mT) ((S.L ^ S.mM : ℕ) * sp S.L S.k j) ∧ Ω' j = ⋃ c ∈ C, cell ((S.L ^ S.mM : ℕ) * sp S.L S.k j) c}
  {h4 : ∀ j, 1 ≤ j → j < S.k → (Ω' j)ᶜ.Nonempty → (Ω' (j + 1)).Nonempty → ((R' * S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k j < setDist (Ω' j)ᶜ (Ω' (j + 1))}

set_option hygiene false in
local notation "S'" => setDomains S R' hR' Ω' h0 h1 h2 h3 h4

variable {Q : PairSetting hG (S')} {ρ : StepRadii} {𝓡 : Set (Root (S') N)} {Y W : Finset (Site (SequenceAverages.N0 S))} {Yt Ys : Set (Tor (ellT S.L S.mT))} {t₀ ν₁ γ₀ : ℝ}
  {Ωb : ℕ → Finset (Site (SequenceAverages.N0 S))} {Sb : ℕ → Set (Fin 4 × Site (SequenceAverages.N0 S))} {ad : Set (Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ)}
  {P : PairData (S') N} {F : BaseForms N (S')}

section Sets

variable {Rb : Fin i → Set (Fin 4 × Site (SequenceAverages.N0 S))} {rb : BoundaryRadii} {𝒟 𝒟' : Set (RepArgs N (SequenceAverages.N0 S) i)}

theorem IsGoodAt.mono (h : IsGoodAt Q 𝒟 Y W Rb Yt Ys t₀ ν₁ γ₀ Ωb rb Sb ad P F) (hD : 𝒟 ⊆ 𝒟') : IsGoodAt Q 𝒟' Y W Rb Yt Ys t₀ ν₁ γ₀ Ωb rb Sb ad P F :=
  fun r f hr hrot hf u hu hur x hx hst hxr hxh hxU => (h r f hr hrot hf u hu hur x hx hst hxr hxh hxU).mono fun _ hz => hD hz

theorem IsGoodAt.inter (h : IsGoodAt Q 𝒟 Y W Rb Yt Ys t₀ ν₁ γ₀ Ωb rb Sb ad P F) (h' : IsGoodAt Q 𝒟' Y W Rb Yt Ys t₀ ν₁ γ₀ Ωb rb Sb ad P F) :
    IsGoodAt Q (𝒟 ∩ 𝒟') Y W Rb Yt Ys t₀ ν₁ γ₀ Ωb rb Sb ad P F :=
  fun r f hr hrot hf u hu hur x hx hst hxr hxh hxU => (h r f hr hrot hf u hu hur x hx hst hxr hxh hxU).and (h' r f hr hrot hf u hu hur x hx hst hxr hxh hxU)

theorem IsGoodAt.forall {ι : Type*} (T : Finset ι) {𝒟 : ι → Set (RepArgs N (SequenceAverages.N0 S) i)} (h : ∀ a ∈ T, IsGoodAt Q (𝒟 a) Y W Rb Yt Ys t₀ ν₁ γ₀ Ωb rb Sb ad P F) :
    IsGoodAt Q {x | ∀ a ∈ T, x ∈ 𝒟 a} Y W Rb Yt Ys t₀ ν₁ γ₀ Ωb rb Sb ad P F :=
  fun r f hr hrot hf u hu hur x hx hst hxr hxh hxU => (Filter.eventually_all_finset T).2 fun a ha => h a ha r f hr hrot hf u hu hur x hx hst hxr hxh hxU

end Sets

variable {h₀ : ℕ} {c C α : ℝ} {Par : Type*} {o : OldTerm N S n Par} {hj : o.j ≤ n + 1} {fl : ScaleForms N (SequenceAverages.N0 S)} {p : Par} {Xd Zs : Set (Tor (ellT S.L S.mT))}
  {ts E : ℝ} {rb : BoundaryRadii} {I : Type*} {anchors : I → Finset (Site (SequenceAverages.N0 (oldSeq S n)))} {m : I → ℕ} {Za : I → Set (Tor (ellT S.L S.mT))} {θmv ϑ : I → ℝ}
  {Rb : Fin (n + 1) → Set (Fin 4 × Site (SequenceAverages.N0 S))} {Ω : ℕ → Set (Tor (ellT S.L S.mT))} {X : Set (Tor (ellT S.L S.mT))}

/-- **An old boundary or relic term is defined near the representatives of a joined pair.** The sets of the term lie in the domain of the pair and in the sets of the new term;
the new term has the radii of the old one, with a margin of at most one; and a rotation which is admissible for the new term is within `4ϑ i/7` of the identity at the anchors of
the old one (`hadr`). The moves over the gauge fields of the pair and of the representative are small (`hs`, `hsx`). -/
theorem OldTerm.isGoodAt [Finite I] (Hi : o.InStep c C X Xd Zs ts E rb Ωb anchors m Za θmv ϑ) (K : MoveConst G h₀ c C) (hSq : MoveSeq h₀ (oldSeq S n))
    (hle : G.carrier ≤ G.complexified) (hnk : n ≤ S.k) (hbig : 2 * (S.L ^ n + 2) < SequenceAverages.N0 S)
    {𝒟 : Set (Finset o.π.Idx)} {𝔘 : (X : Finset o.π.Idx) → Set (PairOn N (o.B.support X))}
    {adm : Finset o.π.Idx → Set (Site (SequenceAverages.N0 (oldSeq S n)) → (Matrix (Fin N) (Fin N) ℂ)ˣ)} (hB : o.B.IsBoundaryShape G 𝒟 𝔘 Ωb rb o.geo o.Sd adm) (hX : o.X ∈ 𝒟)
    (had : adm o.X = o.ad) (hint : o.B.InteriorLocal o.X) (hAn : o.An ⊆ o.B.support o.X) (hO : o.B.HasOpenDomains G 𝒟 Ωb rb o.geo o.Sd adm)
    -- the pair
    {d ρ₀ ρ₁ : ℕ → ℝ} {CJ : ℝ} (hE : ExplicitConditions S G Q.βd P.Ω P.j P.X d ρ₀ ρ₁ CJ P.Ub P.J P.U F.A F.K F.ψ F.p) (M : MovePair Q ρ 𝓡 P n o.j Ω X Xd ts E)
    (hcont : ∀ 𝔄 : Form1 N (SequenceAverages.N0 S), PairData.IsJoined Q ρ 𝓡 .strict (P.move hG o.j Ω X 𝔄 0) → (P.move hG o.j Ω X 𝔄 0).HasRoom Q ρ n (ρ.θ * ρ.β / 8) Zs →
      (∀ i, AnchorMove (S') (m i) X (Za i) P.U 𝔄 (θmv i * 4⁻¹ ^ (n - m i))) → ∀ (r' : Site (SequenceAverages.N0 (oldSeq S n)) → (Matrix (Fin N) (Fin N) ℂ)ˣ)
        (h' : Fin o.j → Form1 N (SequenceAverages.N0 (oldSeq S n))), IsRotation G Ωb rb o.j (o.B.support o.X) r' → (∀ i, ∀ y ∈ anchors i, AnchorBound (r' y) (ϑ i)) →
          IsBoundaryField G rb o.j (o.geo.boundaryBondsIn o.Sd (o.B.support o.X)) h' →
            (pairRestrict (o.B.support o.X) ((P.move hG o.j Ω X 𝔄 0).Ub, (P.move hG o.j Ω X 𝔄 0).J), r', h') ∈ o.B.domain o.X fl p)
    -- the sets
    (hsup : o.B.support o.X ⊆ Y ∩ W) (hblk : ∀ y ∈ blockSet (oldSeq S n) o.𝔅, S.ef y ∈ P.X) (hXd : Xd ⊆ P.X) (hZs : Zs ⊆ P.X)
    (hbd : ∀ (l : Fin o.j) μ y, (μ, y) ∈ o.geo.boundaryBondsIn o.Sd (o.B.support o.X) (l + 1) → (μ, y) ∈ Rb (Fin.castLE hj l)) (hRb : ∀ l, Rb l ⊆ Sb (l + 1))
    -- the moves
    (hs : SmallMove G (oldSeq S n) c P.U (edgeA S P.X F.A) 0 α o.𝔅)
    (hblocks : ∀ (i : Fin o.j) μ y, (μ, y) ∈ o.geo.boundaryBondsIn o.Sd (o.B.support o.X) (i + 1) → ∃ p₁ p₂ : BPt (oldSeq S n),
      MoveBlocks (oldSeq S n) P.U α o.𝔅 i p₁ p₂ μ (crd (oldSeq S n) i ((oldSeq S n).ef y)) ∧ ∀ ν z, (ν, z) ∈ bondsSet S Xd →
        z ∈ twoBlocks (oldSeq S n) p₁ p₂ → z + unit _ ν ∈ twoBlocks (oldSeq S n) p₁ p₂ → z ∈ fineSet S Zs ∧ z + unit _ ν ∈ fineSet S Zs)
    (hsx : ∀ x : RepArgs N (SequenceAverages.N0 S) (n + 1), x.IsBase G → x.LieForms G → IsStepArg hG S Yt Ys Q.βd t₀ (2 * ν₁) γ₀ x.U x.A x.K x.ψ x.p →
      SmallMove G (oldSeq S n) c x.U x.A 0 α o.𝔅 ∧ ∀ μ y, y ∈ blockSet (oldSeq S n) o.𝔅 → y + unit _ μ ∈ blockSet (oldSeq S n) o.𝔅 → vectorBlockSpacing (oldSeq S n) y * ‖x.A μ y‖ < c)
    (hadr : ∀ r ∈ ad, ∀ i, ∀ y ∈ anchors i, AnchorBound (r y) (4 / 7 * ϑ i)) {lam : ℝ} (hlam : lam ≤ 1) {ts' : ℝ} (hts' : ts' < ts) :
    IsGoodAt Q {x | o.IsRead hG hj c α fl p Xd Zs Q.βd ts' E x} Y W Rb Yt Ys t₀ ν₁ γ₀ Ωb ⟨rb.rotation, lam, rb.field⟩ Sb ad P F := by
  intro r h hra hr hh u hu hur x hx hst hxr hxh hxU
  have hb : x.IsBase G := ⟨hx.U_mem, hx.K_mem, hx.ψ_mem, hx.skew, hxr⟩
  have hl : x.LieForms G := ⟨hx.A_mem, hx.p_mem⟩
  obtain ⟨k1, k2⟩ := hsx x hb hl hst
  have hin : ∀ {Z : Set (Tor (ellT S.L S.mT))}, Z ⊆ P.X → ∀ {μ y}, (μ, y) ∈ bondsSet S Z → y ∈ bondsOf (fineSet S P.X) μ := fun hZ _ _ hy => ⟨hZ hy.1, hZ hy.2⟩
  have hsP : ∀ y ∈ o.B.support o.X, S.ef y ∈ P.X := fun y hy => hblk y (Hi.support_blocks y hy)
  refine OldTerm.eventually_isRead_of_joined (hj := hj) (A := edgeA S P.X F.A) (r := r) (h := h) (u := u) Hi K hSq hle hnk hbig hB hX had hint hAn hO M (fun μ y a1 a2 => ?_) hs hblocks hcont
    (fun y hy => ⟨(hr y (Finset.mem_inter.1 (hsup hy)).1).1, fun l l1 l2 l3 l4 => ((hr y (Finset.mem_inter.1 (hsup hy)).1).2 l l1 l2 l3 l4).mono ?_⟩) (hadr r hra)
    (fun l μ y hy => ?_) hb hl hxh hu (fun μ y hy => ?_) (fun μ y a1 a2 => ?_) (fun μ y hy => ?_) (fun y hy => ?_) (fun l μ y hy => ?_) k1 k2 (hadr _ hur) hts'
  · have e1 : y ∈ bondsOf (fineSet S P.X) μ := ⟨hsP _ a1, hsP _ a2⟩
    rw [hE.rep μ y e1]
    change _ = expU (Complex.I • (aC S • edgeA S P.X F.A μ y)) * P.U μ y
    rw [mul_smul]
    exact congrArg (fun M => expU (Complex.I • (aC S • M)) * P.U μ y) (edgeA_of_mem (S := S) (Z := P.X) (A' := F.A) e1).symm
  · have e1 := Hi.rotation_pos l l1 l2
    have e2 : 0 ≤ rb.rotation l * 2⁻¹ ^ (n + 1 - l) := by positivity
    have e3 := mul_le_mul_of_nonneg_right hlam e2
    change 1 + lam * rb.rotation l * 2⁻¹ ^ (n + 1 - l) ≤ 1 + 1 * rb.rotation l * 2⁻¹ ^ (n + 1 - l)
    linarith only [e3]
  · obtain ⟨e1, e2⟩ := hh (Fin.castLE hj l) μ y (hRb _ (hbd l μ y hy))
    refine ⟨e1, e2.trans_le ?_⟩
    have e3 := (Hi.radii.field_mem (l + 1) (Nat.le_add_left 1 l) l.2).1
    have e4 : 0 ≤ rb.field (l + 1) * 2⁻¹ ^ (n + 1 - ((l : ℕ) + 1)) := by positivity
    have e5 := mul_le_mul_of_nonneg_right hlam e4
    change rb.field (l + 1) * (1 + lam * 2⁻¹ ^ (n + 1 - ((l : ℕ) + 1))) / 2 ≤ _
    linarith only [e5]
  · exact (hxU μ y (hy.elim (hin hXd) (hin hZs))).1
  · have e1 : y ∈ bondsOf (fineSet S P.X) μ := ⟨hblk _ a1, hblk _ a2⟩
    refine ⟨(hxU μ y e1).1, (hxU μ y e1).2.trans ?_⟩
    exact congrArg (Ad (u y)) (edgeA_of_mem (S := S) (Z := P.X) (A' := F.A) e1).symm
  · have e1 := innerBondsIn_mono hsup (RepArgs.mem_innerBondsIn_of_isInteriorBond (S := S) hy)
    have e2 := innerBondsIn_subset_bondsIn _ e1
    have e3 : (μ, y) ∈ bondsIn Y := bondsIn_mono Finset.inter_subset_left e2
    exact (hx.eq_J ⟨(μ, y), e3⟩ e2 e1).symm.trans (ite_eq_left ⟨e2, e1⟩)
  · rw [hx.eq_r]
    exact ite_eq_left (Finset.mem_inter.1 (hsup hy)).1
  · rw [hx.eq_h]
    exact ite_eq_left (hbd l μ y hy)

end CoreLean.WilsonLoop

end
