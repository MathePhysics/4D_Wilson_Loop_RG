module

public import CoreLean.WilsonLoop.Core.CentreOuterCover
public import CoreLean.WilsonLoop.Core.ZoneReadFamily

/-!
# The outer hypotheses of the glued family

Core, `prop:third-pair`, `prop:membership-chain`: the third configuration of the argument is a family over the gauge field `U` outside the old region. The glued family is a family over the real centre `U₁`.
We change the gauge field, `centreOuterFamily`, and read the result on the outer set of the zone. Near the transition the form of the argument is measured in the unit `a_h` in place of `a_n` and is small
there (`prop:third-pair`(iii)); this is a second bound of the same family.

* `HasHolderBound.of_scale`: a Hölder bound in the unit `a_h`, read in the layers up to `h`.
* `centreOuterInputs`: the hypotheses of `zoneReadFamily` on the outer representation.
-/

@[expose] public section

open Filter
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages Transports LatticePaths LatticeKappa Blocks WalkLocal PairConcrete RetainedSmallField RetainedVariational RetainedGauge PairTerms SequenceOperators

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {C : CubeSystem} {R₀ : ℕ} [NeZero R₀] {he₀ : C.eM ≤ C.mT} {e R : ℕ} {he : e ≤ C.mT} [NeZero R] {D : DomainSeq C.toScales e he R}
  {D₀ : DomainSeq C.toScales C.eM he₀ R₀} {P : ZoneSetup D₀ G}

/-- A Hölder bound in the unit `a_h`, read in the layers of a sequence which are at most `h`. -/
theorem HasHolderBound.of_scale {S : SeqDom} {β : ℝ} (hβ : 0 ≤ β) {h n : ℕ} {Ω : ℕ → Set (Tor (ellT S.L S.mT))} {X X' : Set (Tor (ellT S.L S.mT))} (hX : X ⊆ X') {t : ℕ → ℝ} {v : ℝ}
    {U : Config N (SequenceAverages.N0 S)} {A : Form1 N (SequenceAverages.N0 S)} (hA : HasHolderBound S β (fun _ ↦ Set.univ) h X' (fun _ ↦ v) U A)
    (hl : ∀ i x, InLayer S Ω n i x → x ∈ fineSet S X → i ≤ h ∧ v ≤ t i) : HasHolderBound S β Ω n X t U A := by
  intro i x hi μ ν x' γ hp hne hd hγ
  obtain ⟨hih, hv⟩ : i ≤ h ∧ v ≤ t i := hl i x hi (hp x (by simp [d1_self]) μ ν).1
  have hL : (1 : ℝ) ≤ S.L := Nat.one_le_cast.2 S.Lpos
  have hpow : (S.L : ℝ) ^ i ≤ (S.L : ℝ) ^ h := pow_le_pow_right₀ hL hih
  have hLi : (0 : ℝ) < (S.L : ℝ) ^ i := pow_pos (zero_lt_one.trans_le hL) i
  have hd₀ : (0 : ℝ) < (d1 x x' : ℝ) := by exact_mod_cast d1_pos hne
  have key := hA h x ⟨le_rfl, Set.mem_univ x, fun hlt ↦ absurd hlt (lt_irrefl h)⟩ μ ν x' γ (fun y hy κ l ↦ (hp y hy κ l).mono fun u (hu : S.ef u ∈ X) ↦ hX hu) hne
    (hd.trans (Nat.pow_le_pow_right S.Lpos hih)) hγ
  have hs : sp S.L S.k i ^ 2 ≤ sp S.L S.k h ^ 2 := by
    refine pow_le_pow_left₀ (Lattices.sp_pos S.Lpos i).le ?_ 2
    unfold sp
    exact mul_le_mul_of_nonneg_right hpow (eta_pos S.Lpos).le
  have hr : ((d1 x x' : ℝ) / (S.L : ℝ) ^ i) ^ (-β) ≤ ((d1 x x' : ℝ) / (S.L : ℝ) ^ h) ^ (-β) :=
    Real.rpow_le_rpow_of_nonpos (div_pos hd₀ (hLi.trans_le hpow)) (div_le_div_of_nonneg_left hd₀.le hLi hpow) (neg_nonpos.2 hβ)
  exact ((mul_le_mul hs (mul_le_mul_of_nonneg_right hr (norm_nonneg _)) (mul_nonneg (Real.rpow_nonneg (div_nonneg hd₀.le hLi.le) _) (norm_nonneg _)) (sq_nonneg _)).trans key).trans hv

/-- **The outer hypotheses of the glued family** (`prop:third-pair`, `prop:membership-chain`): from a holomorphic family over `U` with the explicit conditions and the Hölder bound of the radii
`ρ.narrow σ` on `T`, with the factor `1/8` on the shells `T₂` around the old region, with the bounds `r₀`, `r₁` and the Hölder bound `v` in the unit `a_h` on the set `T'` around the transition, and from the real field `H` with `U₁^{g⁻¹} = e^{ia₀H}U`. -/
theorem ZoneSetup.IsThirdZone.centreOuterInputs {W₂ X Y : Finset (Site C.size)} {w n h : ℕ} {ρ : StepRadii} {θb K b q s β : ℝ} {Λ : ℕ → Finset (Site C.size)} {U₁ : Config N C.size}
    (H : P.IsThirdZone W₂ X Y w n n h ρ θb K b q s β Λ U₁) (hGc : G.carrier ≤ G.complexified) {σ β' : ℝ} {m l m₂ l₂ room : ℕ → ℝ} (hρ : ρ.IsValid N D₀.toSeqDom.L) (hρβ : 0 < ρ.β)
    (hq : CentreOuterNumbers ρ σ n m l room) (hq₂ : CentreShellNumbers ρ n m₂ l₂) (hroom : ∀ i ≤ n, zoneReserve ρ n i ≤ room i ∧ room i ≤ 1 / 8) (hh : h ≤ n)
    {roomE : ℕ → ℝ} {T T₁ T₂ T' : Finset (Site C.size)} {Ω : ℕ → Set (Tor (ellT D₀.toSeqDom.L D₀.toSeqDom.mT))} {TT TS TN O OE : Set (Tor (ellT D₀.toSeqDom.L D₀.toSeqDom.mT))}
    (hΩ : ∀ i, Ω i = C.toTorus (Λ i)) (hTT : TT = C.toTorus T) (hTS : TS = C.toTorus T₂) (hTN : TN = C.toTorus T') (hO : O = C.toTorus P.O) (hOE : OE = C.toTorus P.E)
    {U : Config N C.size} {𝔥 : Form1 N C.size} {p : Site C.size → ℝ} {g : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (hT₁ : T₁ ⊆ T) (hT₂ : T₂ ⊆ T) (hcov : IsNearCover C Λ n P.O T₁ T₂) (hβ' : β' ≤ 1) (hβ₀ : 0 ≤ β')
    (hs₀ : ∀ i ≤ n, Real.sqrt N * ((ρ.narrow σ).factor .large n i * (ρ.narrow σ).ρ₀ i) ≤ 1 / 512) (hs₁ : ∀ i ≤ n, (ρ.narrow σ).factor .large n i * (ρ.narrow σ).ρ₁ i ≤ 1 / 64)
    (hU : IsGField G U) (hU₁ : IsGField G U₁) (hg : ∀ x, g x ∈ G.carrier) (hH : ∀ b ∈ bondsIn (T ∪ T'), 𝔥 b.1 b.2 ∈ G.lie)
    (hm : EqOnBondsIn (T ∪ T') (U₁.gauge g⁻¹) (expMul (C.spacing 0 : ℂ) 𝔥 U)) (hp : ∀ x ∈ T ∪ T', unitNorm U 𝔥 (D.spacingAt x) x ≤ p x)
    (hl : ∀ x ∈ T, ∀ i, InLayer D₀.toSeqDom Ω n i (x.cast D₀.size_eq_N0) →
      i ≤ D.toDomSeq.sc x ∧ ∀ y ∈ T, dist (D₀.toSeqDom.ef (x.cast D₀.size_eq_N0)) (D₀.toSeqDom.ef (y.cast D₀.size_eq_N0)) ≤ C.spacing i → C.spacing i / D.spacingAt y * p y ≤ 1 / 1024)
    -- far from the old region, and in the shells around it
    (hl₁ : ∀ x ∈ T₁, ∀ i, InLayer D₀.toSeqDom Ω n i (x.cast D₀.size_eq_N0) → ∀ y ∈ T₁, dist (D₀.toSeqDom.ef (x.cast D₀.size_eq_N0)) (D₀.toSeqDom.ef (y.cast D₀.size_eq_N0)) ≤ C.spacing i → C.spacing i / D.spacingAt y * p y ≤ m i)
    (hl₂ : ∀ x ∈ T₂, ∀ i, InLayer D₀.toSeqDom Ω n i (x.cast D₀.size_eq_N0) → ∀ y ∈ T₂, dist (D₀.toSeqDom.ef (x.cast D₀.size_eq_N0)) (D₀.toSeqDom.ef (y.cast D₀.size_eq_N0)) ≤ C.spacing i → C.spacing i / D.spacingAt y * p y ≤ m₂ i)
    (hlb₁ : ∀ x ∈ T₁, ∀ i, InLayer D₀.toSeqDom Ω n i (x.cast D₀.size_eq_N0) → IsLinkBound U (C.spacing i) i β' x 𝔥 (l i))
    (hlb₂ : ∀ x ∈ T₂, ∀ i, InLayer D₀.toSeqDom Ω n i (x.cast D₀.size_eq_N0) → IsLinkBound U (C.spacing i) i β' x 𝔥 (l₂ i))
    -- around the transition, in the unit `a_h`
    {r₀ r₁ m' v l' : ℝ} (hv : 0 ≤ v) (hl' : l' < 1 / 256) (hm' : m' ∈ Set.Icc 0 (1 / 1024)) (hr₀ : r₀ + 10 * m' ≤ q) (hr₁ : r₁ + 10 * m' ≤ q) (hr₀' : Real.sqrt N * r₀ ≤ 1 / 512) (hr₁' : r₁ ≤ 1 / 64)
    (hln : ∀ x ∈ T', h ≤ D.toDomSeq.sc x ∧ ∀ y ∈ T', dist (D₀.toSeqDom.ef (x.cast D₀.size_eq_N0)) (D₀.toSeqDom.ef (y.cast D₀.size_eq_N0)) ≤ C.spacing h → C.spacing h / D.spacingAt y * p y ≤ m')
    (hT : P.O ⊆ T) (hZ : P.E ⊆ T') (hE : ∀ x ∈ P.E, ∀ μ ν, plaqCorners x μ ν ⊆ T')
    (hlz : ∀ x ∈ P.E, ∀ i ≤ P.j, x ∈ layerOf P.Ω P.j P.E i → i ≤ h ∧ C.spacing i / C.spacing h * q ≤ innerNu ρ K * ρ.ρ₀ i)
    (hlbn : ∀ x ∈ T', IsLinkBound U (C.spacing h) h β' x 𝔥 l')
    (hroomE : ∀ i ≤ h, (layerOf P.Ω P.j P.E i).Nonempty → v + 600 * l' * (1 + 20 * v) ≤ (ρ.factor .large n i - roomE i) * ρ.ρ₁ i)
    -- the family over `U`
    {W : ℂ → Config N (SequenceAverages.N0 D₀.toSeqDom)} {F : ℂ → BaseForms N D₀.toSeqDom}
    (hW : ∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ μ x, AnalyticAt ℂ (fun z ↦ (W z μ x : Matrix (Fin N) (Fin N) ℂ)) (y * Complex.I))
    (hF : ∀ y ∈ Set.Icc (-1 : ℝ) 1, FormsAnalyticAt (S := D₀.toSeqDom) TT F (y * Complex.I) ∧ FormsAnalyticAt (S := D₀.toSeqDom) TN F (y * Complex.I))
    (hr : ∀ᶠ x : ℝ in 𝓝 0, (∀ μ y, W x μ y ∈ G.carrier) ∧ FormsReal (S := D₀.toSeqDom) G TT (F x) ∧ FormsReal (S := D₀.toSeqDom) G TN (F x))
    (hfar : ∀ y ∈ Set.Icc (-1 : ℝ) 1, ExplicitConditions D₀.toSeqDom G β Ω n TT ((ρ.narrow σ).factor .large n) (ρ.narrow σ).ρ₀ (ρ.narrow σ).ρ₁ ρ.CJ (W (y * Complex.I))
      (current (aC D₀.toSeqDom) P.lie (W (y * Complex.I))) (U.cast D₀.size_eq_N0) (F (y * Complex.I)).A (F (y * Complex.I)).K (F (y * Complex.I)).ψ (F (y * Complex.I)).p)
    (hshell : ∀ y ∈ Set.Icc (-1 : ℝ) 1, ExplicitConditions D₀.toSeqDom G β Ω n TS (fun _ ↦ 1 / 8) ρ.ρ₀ ρ.ρ₁ ρ.CJ (W (y * Complex.I))
      (current (aC D₀.toSeqDom) P.lie (W (y * Complex.I))) (U.cast D₀.size_eq_N0) (F (y * Complex.I)).A (F (y * Complex.I)).K (F (y * Complex.I)).ψ (F (y * Complex.I)).p)
    (hnear : ∀ y ∈ Set.Icc (-1 : ℝ) 1, ExplicitConditions D₀.toSeqDom G β (fun _ ↦ Set.univ) h TN (fun _ ↦ 1) (fun _ ↦ r₀) (fun _ ↦ r₁) ρ.CJ (W (y * Complex.I))
      (current (aC D₀.toSeqDom) P.lie (W (y * Complex.I))) (U.cast D₀.size_eq_N0) (F (y * Complex.I)).A (F (y * Complex.I)).K (F (y * Complex.I)).ψ (F (y * Complex.I)).p)
    (hEH : ∀ y ∈ Set.Icc (-1 : ℝ) 1, HasHolderBound D₀.toSeqDom β' Ω n TT (fun i ↦ (ρ.narrow σ).factor .large n i * (ρ.narrow σ).ρ₁ i) (U.cast D₀.size_eq_N0) (F (y * Complex.I)).A)
    (hES : ∀ y ∈ Set.Icc (-1 : ℝ) 1, HasHolderBound D₀.toSeqDom β' Ω n TS (fun i ↦ 1 / 8 * ρ.ρ₁ i) (U.cast D₀.size_eq_N0) (F (y * Complex.I)).A)
    (hEN : ∀ y ∈ Set.Icc (-1 : ℝ) 1, HasHolderBound D₀.toSeqDom β' (fun _ ↦ Set.univ) h TN (fun _ ↦ v) (U.cast D₀.size_eq_N0) (F (y * Complex.I)).A)
    (hA : ∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ x ∈ T, ∀ i, InLayer D₀.toSeqDom Ω n i (x.cast D₀.size_eq_N0) →
      ∀ x', d1 x x' ≤ C.L ^ i → (∀ κ l, plaqCorners x' κ l ⊆ T) → unitNorm U (Form1.cast D₀.size_eq_N0.symm (F (y * Complex.I)).A) (C.spacing i) x' ≤ 1 / 128) :
    let V := fun z ↦ (W z).cast D₀.size_eq_N0.symm
    let F' := fun z ↦ (F z).thirdChanged (U.cast D₀.size_eq_N0) ((U₁.gauge g⁻¹).cast D₀.size_eq_N0) (Form1.cast D₀.size_eq_N0 𝔥) (fun x ↦ g (Site.cast D₀.size_eq_N0.symm x))
    let A := fun z ↦ Form1.cast D₀.size_eq_N0.symm (F' z).A
    let E := fun z ↦ (⟨(F' z).K, (F' z).ψ, (F' z).p⟩ : SecondEntryForms N (SequenceAverages.N0 D₀.toSeqDom)).cast D₀.size_eq_N0.symm
    (∀ y ∈ Set.Icc (-1 : ℝ) 1, P.Holds P.O P.dO ((V (y * Complex.I)).gauge g) (A (y * Complex.I)) (E (y * Complex.I)) ∧
      P.Holds P.E P.dOZ ((V (y * Complex.I)).gauge g) (A (y * Complex.I)) (E (y * Complex.I)) ∧ ∀ x ∈ P.E, unitNorm P.U (A (y * Complex.I)) (C.spacing P.h) x ≤ 2 * q) ∧
    (∀ y ∈ Set.Icc (-1 : ℝ) 1, HasHolderBound D₀.toSeqDom β' Ω n O (fun i ↦ ρ.factor .large n i * ρ.ρ₁ i) (P.U.cast D₀.size_eq_N0) (Form1.cast D₀.size_eq_N0 (A (y * Complex.I))) ∧
      HasHolderBound D₀.toSeqDom β' Ω n OE (fun i ↦ (ρ.factor .large n i - roomE i) * ρ.ρ₁ i) (P.U.cast D₀.size_eq_N0) (Form1.cast D₀.size_eq_N0 (A (y * Complex.I)))) ∧
    (∀ y ∈ Set.Icc (-1 : ℝ) 1, (∀ μ x, AnalyticAt ℂ (fun z ↦ ((V z).gauge g μ x : Matrix (Fin N) (Fin N) ℂ)) (y * Complex.I)) ∧
      (∀ a ∈ bondsIn P.O, AnalyticAt ℂ (fun z ↦ A z a.1 a.2) (y * Complex.I)) ∧ SecondEntryForms.IsAnalyticOn P.O (fun z ↦ (E z).offDiag) (y * Complex.I)) ∧
    ∀ᶠ x : ℝ in 𝓝 0, IsGField G ((V x).gauge g) ∧ (∀ a ∈ bondsIn P.O, A x a.1 a.2 ∈ G.lie) ∧ (E x).offDiag.IsRealOn G P.O := by
  intro V F' A E
  subst hTT hTS hTN hO hOE
  have hnk : n ≤ D₀.toSeqDom.k := H.scale ▸ P.scale
  have hβ : β ∈ Set.Icc 0 1 := H.exponent ▸ P.exponent
  have hsub : bondsIn T ⊆ bondsIn (T ∪ T') := bondsIn_mono Finset.subset_union_left
  have hsub' : bondsIn T' ⊆ bondsIn (T ∪ T') := bondsIn_mono Finset.subset_union_right
  have hΛ : Λ 0 = Finset.univ := H.layers ▸ P.zero
  have hanti (i) (hi : i < n) : Λ (i + 1) ⊆ Λ i := by
    rw [← H.layers]
    exact P.anti i (hi.trans_eq H.scale.symm)
  have hf (i) (_ : i ≤ n) : 3 / 16 ≤ ρ.factor .large n i := by
    obtain ⟨_, _, _, _, hn, _⟩ := H.band
    have h := (hn.target i).1.trans (innerTarget_le_zoneTarget (n := n) (j := n) hρ i)
    rwa [zoneTarget, ite_eq_right (lt_irrefl n)] at h
  have hsm (i) : ρ.ρ₁ i ≤ 1 / 64 ∧ Real.sqrt N * ρ.ρ₀ i ≤ 1 / 512 := by
    obtain ⟨_, _, _, _, hn, _⟩ := H.band
    exact ⟨(hn.small i).1.2, (hn.small i).2⟩
  have far := centreOuterCover (D := D) (X := P.O) (T := T) (T₁ := T₁) (T₂ := T₂) (Y := C.toTorus P.O) (YT := C.toTorus T) (Y₂ := C.toTorus T₂) (Λ := Λ) (Ω := Ω) (U := U) (U₁ := U₁) (H := 𝔥) (p := p) (g := g)
    (W := W) (F := F) (β := β) (β' := β') (m := m) (l := l) (m₂ := m₂) (l₂ := l₂) (room := room) D₀ P.lie hGc hρ hρβ hq hq₂ hroom hf hsm hΩ rfl rfl rfl hT₁ hT₂ hcov P.size hβ hβ' hΛ hanti hnk hs₀ hs₁
    hU hU₁ hg (fun b hb ↦ hH b (hsub hb)) (fun b hb ↦ hm b (hsub hb)) (fun x hx ↦ hp x (Finset.mem_union_left _ hx)) hl hl₁ hl₂ hlb₁ hlb₂ hW
    (fun y hy ↦ (hF y hy).1) (hr.mono fun _ hx ↦ ⟨hx.1, hx.2.1⟩) hfar hshell hEH hES hA
  have top (x : Site C.size) (i : ℕ) (hi : InLayer D₀.toSeqDom (fun _ ↦ Set.univ) h i (x.cast D₀.size_eq_N0)) : i = h := hi.le.eq_or_lt.resolve_right (fun hlt ↦ hi.notMem hlt (Set.mem_univ _))
  have near := thirdCentreOuter (D := D) (X := T') (j := h) (d := fun _ ↦ 1) (ρ₀ := fun _ ↦ r₀) (ρ₁ := fun _ ↦ r₁) (m := fun _ ↦ m') (CJ := ρ.CJ) (β := β) (Ω := fun _ ↦ Set.univ) (U := U) (U₁ := U₁)
    (H := 𝔥) (p := p) (g := g) (r := 0) (W := W) (F := F) D₀ P.lie hGc (ZoneSetup.zoneCubes D₀ T') P.size hβ rfl (hh.trans hnk) (fun i _ ↦ by rw [one_mul]; exact hr₀') (fun i _ ↦ by rw [one_mul]; exact hr₁')
    (zero_lt_one.trans_le hρ.one_le_CJ) hU₁ hg (fun b hb ↦ hH b (hsub' hb)) (fun b hb ↦ hm b (hsub' hb)) (fun x hx ↦ hp x (Finset.mem_union_right _ hx)) (fun _ _ ↦ hm')
    (fun x hx i hi ↦ by obtain rfl := top x i hi; exact hln x hx) hW (fun y hy ↦ (hF y hy).2) (hr.mono fun _ hx ↦ ⟨hx.1, hx.2.2⟩) hnear
  have eV (z : ℂ) : ((V z).gauge g).cast D₀.size_eq_N0 = (W z).gauge (fun x ↦ g (Site.cast D₀.size_eq_N0.symm x)) := by
    rw [Config.cast_gauge]
    refine congrArg₂ Config.gauge ?_ rfl
    unfold V
    rw [Config.cast_cast, Config.cast_rfl]
  have out := H.thirdPairOuter (D := D₀) (T := T) (T' := T') (V := fun z ↦ (V z).gauge g) (F := F') (r₀ := fun _ ↦ 1 * r₀ + 10 * m') (r₁ := fun _ ↦ 1 * r₁ + 10 * m') (rs := zoneReserve ρ n) hρ rfl (fun _ _ ↦ le_rfl) hT hZ hE
    (by rw [one_mul]; exact hr₀) (by rw [one_mul]; exact hr₁) hlz (fun y hy ↦ by simp only [eV]; exact far.1 y hy) far.2.1 (far.2.2.1.mono fun x hx ↦ ⟨by rw [eV]; exact hx.1, hx.2⟩)
    (fun y hy ↦ by
      dsimp only
      rw [eV, H.exponent, H.coefficient, H.scale, H.centre, H.layers, ← funext hΩ]
      exact far.2.2.2.1 y hy)
    (fun y hy ↦ by
      dsimp only
      rw [eV, H.exponent, H.coefficient, H.centre]
      exact near.2.2.2 y hy)
  refine ⟨out.1, fun y hy ↦ ?_, out.2.1, out.2.2⟩
  have eA : Form1.cast D₀.size_eq_N0 (A (y * Complex.I)) = (F' (y * Complex.I)).A := by
    unfold A
    rw [Form1.cast_cast, Form1.cast_rfl]
  rw [eA, H.centre]
  constructor
  · exact far.2.2.2.2 y hy
  -- near the old region, in the unit `a_h`
  obtain ⟨A₀, hA₀⟩ : ∃ A₀ : Form1 N C.size, A₀ = Form1.cast D₀.size_eq_N0.symm (F (y * Complex.I)).A := ⟨_, rfl⟩
  have hFA : (F (y * Complex.I)).A = Form1.cast D₀.size_eq_N0 A₀ := by rw [hA₀, Form1.cast_cast, Form1.cast_rfl]
  have hr₁q : r₁ ≤ 1 / 2048 := by
    obtain ⟨_, _, _, _, hn, _⟩ := H.band
    linarith only [hr₁, hm'.1, hn.twist.2.1]
  have hsup (x : Site C.size) (hx : ∀ κ l, plaqCorners x κ l ⊆ T') : unitNorm U A₀ (C.spacing h) x ≤ 1 / 128 := by
    have hq := hnear y hy
    have eW : W (y * Complex.I) = ((W (y * Complex.I)).cast D₀.size_eq_N0.symm).cast D₀.size_eq_N0 := by rw [Config.cast_cast, Config.cast_rfl]
    have eJ : current (aC D₀.toSeqDom) P.lie (W (y * Complex.I)) = Form1.cast D₀.size_eq_N0 (Form1.cast D₀.size_eq_N0.symm (current (aC D₀.toSeqDom) P.lie (W (y * Complex.I)))) := by
      rw [Form1.cast_cast, Form1.cast_rfl]
    rw [eJ, hFA, eW] at hq
    have hu := unitNorm_thirdZone (X := T') (h := h) (d := fun _ ↦ 1) (r₀ := fun _ ↦ r₀) (r₁ := fun _ ↦ r₁) (CJ := ρ.CJ) (U := U) (A := A₀) D₀ hq hx
    linarith only [hu, hr₁q]
  have nearH := centreOuterHolder (β := β') (n := h) (O := T') (U := U) (U₁ := U₁) (g := g) (Ω := fun _ ↦ Set.univ) (A := A₀) (H := 𝔥) (h := fun _ ↦ v) (l := fun _ ↦ l') D₀ rfl hU hg hβ'
    (fun b hb ↦ hm b (hsub' hb)) (fun _ ↦ hv) (fun _ _ ↦ hl') (fun i _ x hx hxi ↦ by
      obtain rfl := top x i hxi
      exact ⟨hlbn x hx, fun x' _ hx' ↦ hsup x' hx'⟩) (hFA ▸ hEN y hy)
  have hform : (F' (y * Complex.I)).A = Form1.cast D₀.size_eq_N0 (AdF1 g (movedForm (C.spacing 0) A₀ (-𝔥))) := by
    change AdF1 (fun x ↦ g (Site.cast D₀.size_eq_N0.symm x)) (movedForm (a0 D₀.toSeqDom) (F (y * Complex.I)).A (-(Form1.cast D₀.size_eq_N0 𝔥))) = _
    rw [hFA, D₀.a0_toSeqDom]
    funext μ x
    rw [Form1.cast_apply_eq]
    change Ad (g (x.cast D₀.size_eq_N0.symm)) (movedForm (C.spacing 0) (Form1.cast D₀.size_eq_N0 A₀) (-(Form1.cast D₀.size_eq_N0 𝔥)) μ x) =
      Ad (g (x.cast D₀.size_eq_N0.symm)) (movedForm (C.spacing 0) A₀ (-𝔥) μ (x.cast D₀.size_eq_N0.symm))
    rw [movedForm_apply, movedForm_apply, Pi.neg_apply, Pi.neg_apply, Pi.neg_apply, Pi.neg_apply, Form1.cast_apply_eq, Form1.cast_apply_eq]
  rw [hform]
  refine HasHolderBound.of_scale (S := D₀.toSeqDom) (Ω := Ω) (n := n) (h := h) (X := C.toTorus P.E) (X' := C.toTorus T') (v := v + 600 * l' * (1 + 20 * v)) hβ₀ (C.toScales.toTorus_mono hZ) nearH fun i x hi hx ↦ ?_
  obtain ⟨x, rfl⟩ := Site.cast_surjective D₀.size_eq_N0 x
  have hxE : x ∈ P.E := D₀.ef_cast_mem_toTorus_iff.1 hx
  have hli : x ∈ layerOf P.Ω P.j P.E i := by
    rw [H.layers, H.scale]
    exact ((D₀.inLayer_toTorus_iff (Ω := Λ) (j := n) hxE).1 (by rw [← funext hΩ]; exact hi)).2
  have hih : i ≤ h := (hlz x hxE i (H.scale ▸ hi.le) hli).1
  exact ⟨hih, hroomE i hih ⟨x, hli⟩⟩

end CoreLean.WilsonLoop

end
