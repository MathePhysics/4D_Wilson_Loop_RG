module

public import CoreLean.WilsonLoop.Core.InnerPairs
public import CoreLean.WilsonLoop.Core.OuterSecondEntry

@[expose] public section

/-!
# The terms of the inner integral depend on the pair only

Core, `prop:inner-pairs`(iii) with `lem:second-entry`(i): the mean, the potentials of its tail, and the functions `𝖤^ã(X; q, A^{out})` depend on the quadruple
through its configuration and its second entry at the interior bonds.

* `SEProper.prodK`: the products of two families which depend on the second entry only.
* `ActStep.SameOn`: two quadruples which represent the same pair on a set of sites; `ActStep.SameOn.localMean`, `ActStep.SameOn.tailPot`,
  `ActStep.SameOn.tailOuterPot`.
* `ActStep.innerE_pair`: the functions `𝖤^ã(X')` at two systems whose pairs and outer fields are related by a gauge transformation.
-/

open Set
open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages
  RetainedGauge RetainedUnit SequenceOperators CompressedInverse ConcretePairing RetainedSmallField Contracted Contracted.Grid GridMaps
open CoreLean.WilsonLoop (cubeSet)

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

set_option hygiene false in
local notation "TT" => walkSeq S n mw hmw hC

namespace ActStep

variable {G : GaugeGroup N} {hG : G.LieInput} {rM : ℝ} {F : ActNums} {S : SeqDom} {n : ℕ} {hj : n + 1 ≤ S.k}
  {mw : ℕ} {hmw : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw} {γ CD : ℝ}
  {ΩD : Set (Tor (ellT S.L S.mT))} [Fact (S.IsWide ΩD)] (A : ActStep hG rM F hj hmw hC ΩD γ CD)

/-- **Two quadruples which represent the same pair on a set `D`**: of the core, admissible on `D`, with the same configuration at the bonds of `D` and the same
second entry at its interior bonds. -/
structure SameOn (D : Set (Site (SequenceAverages.N0 (TT)))) (q q' : Quad (TT) N) : Prop where
  ok : VOk G q
  ok' : VOk G q'
  adm : Admissible A.hD F.RW (F.dom G γ (T := TT) n (hM := A.hM) (hR := A.hR)) D q
  adm' : Admissible A.hD F.RW (F.dom G γ (T := TT) n (hM := A.hM) (hR := A.hR)) D q'
  U_eq : ∀ μ x, x ∈ D → x + unit _ μ ∈ D → q'.U μ x = q.U μ x
  J_eq : JAgree D q q'

namespace SameOn

variable {A} {D D' : Set (Site (SequenceAverages.N0 (TT)))} {q q' : Quad (TT) N}

theorem mono (h : A.SameOn D q q') (hD : D' ⊆ D) : A.SameOn D' q q' :=
  ⟨h.ok, h.ok', h.adm.mono hD, h.adm'.mono hD, fun μ x h1 h2 => h.U_eq μ x (hD h1) (hD h2), h.J_eq.mono hD⟩

/-- The quadruple with the configuration of `q` and the forms of `q'`. -/
theorem mid (h : A.SameOn D q q') : (⟨q.U, q'.K, q'.ψ, q'.p⟩ : Quad (TT) N).EqOn q' D ∧ VOk G (⟨q.U, q'.K, q'.ψ, q'.p⟩ : Quad (TT) N) ∧
    JAgree D q ⟨q.U, q'.K, q'.ψ, q'.p⟩ := by
  refine ⟨⟨fun _ _ => rfl, fun μ x h1 h2 => ⟨(h.U_eq μ x h1 h2).symm, rfl⟩, fun _ _ _ _ _ _ _ => rfl⟩, ⟨h.ok.1, h.ok'.2⟩, fun μ x hx => ?_⟩
  refine Eq.trans ?_ (h.J_eq μ x hx)
  have hI : IsInteriorBond (TT) D μ x := isInteriorBond_of_six hx
  exact quadJ_congr_interior (Φ := q') (Φ' := ⟨q.U, q'.K, q'.ψ, q'.p⟩) hI (fun ν y h1 h2 => (h.U_eq ν y h1 h2).symm) rfl rfl rfl

/-- **The operators for the polymers in `X'` are the same** if the quadruples represent the same pair on the part of `X'^-` in the zone of the walks. -/
theorem sameOps (hRX : 32 * S.L ≤ F.RX + 9) {X' : Finset (scaleGrid S (n + 1)).Idx} (h : A.SameOn (A.Zm X' ∩ walkZone A.hD F.RW) q q') : A.SameOps X' q q' :=
  fun Z hZ Z₀ hZ₀ s hs S' hS' => by
    obtain ⟨m1, m2, m3⟩ := h.mid
    have hm := admissible_eqOn h.adm' m1
    have hsub : ∀ ω : RWalk A.hD F.RW, A.cf Z₀ s ω ≠ 0 → ω.X ⊆ A.Zm X' ∩ walkZone A.hD F.RW := fun ω hc =>
      Set.subset_inter ((A.cf_sub Z₀ hZ₀ hs _ hc).trans (Zm_mono A hZ)) ω.X_sub_walkZone
    obtain ⟨b, hb⟩ := A.famΓ hS'
    obtain ⟨b', hb'⟩ := A.famT hS'
    constructor
    · unfold opΓ
      refine tsum_congr fun ι => ?_
      by_cases hc : A.cf Z₀ s (A.ωΓ S' ι) = 0
      · rw [hc]; exact zero_smul_two _ _
      · have hX := hsub _ hc
        rw [← hb.local_quad ι _ _ (m1.mono hX), A.seΓ S' hRX ι q _ h.ok m2 (h.adm.mono hX) (hm.mono hX) rfl (m3.mono hX)]
    · unfold opT
      refine tsum_congr fun ι => ?_
      by_cases hc : A.cf Z₀ s (A.ωT S' ι) = 0
      · rw [hc]; exact zero_smul_two _ _
      · have hX := hsub _ hc
        rw [← hb'.local_quad ι _ _ (m1.mono hX), A.seT S' hRX ι q _ h.ok m2 (h.adm.mono hX) (hm.mono hX) rfl (m3.mono hX)]

end SameOn

/-! ### The mean and the potentials of its tail -/

section Mean

variable (Sb : Set (Bd S n)) (r : ℝ) (hRX : 32 * S.L ≤ F.RX + 9)

include hRX

/-- **The family of the mean is proper.** -/
theorem seMean : SEProper (F.dom G γ (T := TT) n (hM := A.hM) (hR := A.hR)) (VOk G) (A.meanω Sb) (A.meanK Sb) := by
  rintro ⟨⟨ι₁, ι₂⟩, hl⟩ Φ Φ' hO hO' hΦ hΦ' hU hJ
  have hsub : ∀ ω' : RWalk A.hD F.RW, (∀ q ∈ ω'.cubes, q ∈ (A.meanω Sb ⟨⟨ι₁, ι₂⟩, hl⟩).cubes) → ω'.X ⊆ (A.meanω Sb ⟨⟨ι₁, ι₂⟩, hl⟩).X := fun ω' h x hx => by
    obtain ⟨q, hq, hx⟩ := Set.mem_iUnion₂.1 hx
    exact Set.mem_iUnion₂.2 ⟨q, h q hq, hx⟩
  have s1 := hsub (A.ωI Sb ι₁) fun q hq => List.mem_append_left _ hq
  have s2 := hsub (A.ωΓ (bStarO S n) ι₂) fun q hq => List.mem_append_right _ hq
  have e1 := A.seI Sb hRX ι₁ Φ Φ' hO hO' (hΦ.mono s1) (hΦ'.mono s1) hU (hJ.mono s1)
  have e2 := A.seΓ (bStarO S n) hRX ι₂ Φ Φ' hO hO' (hΦ.mono s2) (hΦ'.mono s2) hU (hJ.mono s2)
  change ((restrBonds (ulpS S mw hmw hC Sb)).comp ((A.KI Sb ι₁ Φ').comp (restrBonds (ulpS S mw hmw hC Sb)))).comp
    ((A.KΓ (bStarO S n) ι₂ Φ').comp (restrBonds (ulpS S mw hmw hC (bStarO S n \ Sb)))) = _
  rw [e1, e2]
  rfl

/-- **The family of the tail is proper.** -/
theorem seGammaTail : SEProper (F.dom G γ (T := TT) n (hM := A.hM) (hR := A.hR)) (VOk G) (A.gammaTailω Sb) (A.gammaTailK Sb r) := by
  rintro ⟨⟨ι₁, ι₂⟩, hl⟩ Φ Φ' hO hO' hΦ hΦ' hU hJ
  have hsub : ∀ ω' : RWalk A.hD F.RW, (∀ q ∈ ω'.cubes, q ∈ (A.gammaTailω Sb ⟨⟨ι₁, ι₂⟩, hl⟩).cubes) → ω'.X ⊆ (A.gammaTailω Sb ⟨⟨ι₁, ι₂⟩, hl⟩).X :=
    fun ω' h x hx => by
      obtain ⟨q, hq, hx⟩ := Set.mem_iUnion₂.1 hx
      exact Set.mem_iUnion₂.2 ⟨q, h q hq, hx⟩
  have s1 := hsub (A.ωΓ (bStarO S n) ι₁) fun q hq => List.mem_append_left _ hq
  have s2 := hsub (A.meanω Sb ι₂) fun q hq => List.mem_append_right _ hq
  have e1 := A.seΓ (bStarO S n) hRX ι₁ Φ Φ' hO hO' (hΦ.mono s1) (hΦ'.mono s1) hU (hJ.mono s1)
  have e2 := A.seMean Sb hRX ι₂ Φ Φ' hO hO' (hΦ.mono s2) (hΦ'.mono s2) hU (hJ.mono s2)
  change ((restrBonds (ulpS S mw hmw hC Sb)).comp (A.KΓ (bStarO S n) ι₁ Φ')).comp (tailCf r (A.meanω Sb) ι₂ • A.meanK Sb ι₂ Φ') = _
  rw [e1, e2]
  rfl

variable {Sb r} {Φ Φ' : Quad (TT) N} {f f' : LBond (TT) → Matrix (Fin N) (Fin N) ℂ}

/-- **The mean depends on the pair and on the outer field on the part of `X_r(b)` in the zone of the walks only.** -/
theorem SameOn.localMean (hγr : 0 ≤ F.γr) (hSb : Sb ⊆ bStarO S n) (hr1 : (TT).toContSeq.r1 (1 / 4) F.δI ≤ (((TT).R * (TT).L ^ (TT).mM : ℕ) : ℝ))
    {c : LBond (TT)} (h : A.SameOn (nearSet r F.RW (cm c) ∩ walkZone A.hD F.RW) Φ Φ') (hf : ∀ c', cm c' ∈ nearSet r F.RW (cm c) ∩ walkZone A.hD F.RW → f' c' = f c') :
    A.localMean Sb r Φ' f' c = A.localMean Sb r Φ f c := by
  obtain ⟨m1, m2, m3⟩ := h.mid
  have hm := admissible_eqOn h.adm' m1
  refine (A.localMean_congr hγr hSb hr1 (admissible_of_inter_walkZone hm) m1 (f' := f') fun _ _ => rfl).symm.trans ?_
  refine Eq.trans ?_ (A.localMean_congr hγr hSb hr1 (admissible_of_inter_walkZone h.adm) ⟨fun _ _ => rfl, fun _ _ _ _ => ⟨rfl, rfl⟩, fun _ _ _ _ _ _ _ => rfl⟩ (fun c' hc' => (hf c' hc').symm)).symm
  refine congrFun (tsum_congr fun ι => ?_) c
  have hX := Set.subset_inter (NearIdx.X_sub A.hsep ι) (A.meanω Sb ι.1).X_sub_walkZone
  rw [A.seMean Sb hRX ι.1 Φ _ h.ok m2 (h.adm.mono hX) (hm.mono hX) rfl (m3.mono hX)]

variable {Y : Finset A.cubes.Idx} {fi fi' : LBond (TT) → Matrix (Fin N) (Fin N) ℂ}

/-- **The potentials of the tail depend on the pair and on the fields on the part of `Y` in the zone of the walks only.** -/
theorem SameOn.tailPot (hγr : 0 ≤ F.γr) (hSb : Sb ⊆ bStarO S n) (h : A.SameOn (cubeSet A.cubes Y ∩ walkZone A.hD F.RW) Φ Φ')
    (hfi : ∀ c, cm c ∈ cubeSet A.cubes Y ∩ walkZone A.hD F.RW → fi' c = fi c) (hf : ∀ c, cm c ∈ cubeSet A.cubes Y ∩ walkZone A.hD F.RW → f' c = f c) :
    A.tailPot Sb r Y Φ' fi' f' = A.tailPot Sb r Y Φ fi f := by
  obtain ⟨m1, m2, m3⟩ := h.mid
  have hm := admissible_eqOn h.adm' m1
  refine (A.tailPot_congr hγr hSb (admissible_of_inter_walkZone hm) m1 (fi' := fi') (f' := f') (fun _ _ => rfl) fun _ _ => rfl).symm.trans ?_
  refine Eq.trans ?_ (A.tailPot_congr hγr hSb (admissible_of_inter_walkZone h.adm) ⟨fun _ _ => rfl, fun _ _ _ _ => ⟨rfl, rfl⟩, fun _ _ _ _ _ _ _ => rfl⟩ (fun c hc => (hfi c hc).symm)
    fun c hc => (hf c hc).symm).symm
  refine congrArg (fun P : LBond (TT) → Mat => linPair fi' (fun _ => P) Y) (tsum_congr fun ι => ?_)
  have hX := Set.subset_inter (dom_X_subset ι) (A.gammaTailω Sb ι.1).X_sub_walkZone
  rw [A.seGammaTail Sb r hRX ι.1 Φ _ h.ok m2 (h.adm.mono hX) (hm.mono hX) rfl (m3.mono hX)]

/-- **The potentials of the outer field alone depend on the pair and on the field on the part of `Y` in the zone of the walks only.** -/
theorem SameOn.tailOuterPot (hγr : 0 ≤ F.γr) (hSb : Sb ⊆ bStarO S n) (h : A.SameOn (cubeSet A.cubes Y ∩ walkZone A.hD F.RW) Φ Φ')
    (hf : ∀ c, cm c ∈ cubeSet A.cubes Y ∩ walkZone A.hD F.RW → f' c = f c) : A.tailOuterPot Sb r Y Φ' f' = A.tailOuterPot Sb r Y Φ f := by
  obtain ⟨m1, m2, m3⟩ := h.mid
  have hm := admissible_eqOn h.adm' m1
  refine (A.tailOuterPot_congr hγr hSb (admissible_of_inter_walkZone hm) m1 (f' := f') fun _ _ => rfl).symm.trans ?_
  refine Eq.trans ?_ (A.tailOuterPot_congr hγr hSb (admissible_of_inter_walkZone h.adm) ⟨fun _ _ => rfl, fun _ _ _ _ => ⟨rfl, rfl⟩, fun _ _ _ _ _ _ _ => rfl⟩ fun c hc => (hf c hc).symm).symm
  refine congrArg Neg.neg (Finset.sum_congr rfl fun q hq => Finset.sum_congr rfl fun c _ => ?_)
  have hq' := (Finset.mem_filter.1 hq).2
  have h1 := A.cubeSet_mono (hq' ▸ Finset.subset_union_left : q.1 ⊆ Y)
  have h2 := A.cubeSet_mono (hq' ▸ Finset.subset_union_right : q.2 ⊆ Y)
  have e1 : walkPot A.cubes (S.L ^ n) (A.meanω Sb) (A.headK Sb r) q.1 (⟨Φ.U, Φ'.K, Φ'.ψ, Φ'.p⟩ : Quad (TT) N) f' =
      walkPot A.cubes (S.L ^ n) (A.meanω Sb) (A.headK Sb r) q.1 Φ f' := tsum_congr fun ι => by
    have hX := Set.subset_inter ((dom_X_subset ι).trans h1) (A.meanω Sb ι.1).X_sub_walkZone
    unfold headK
    rw [A.seMean Sb hRX ι.1 Φ _ h.ok m2 (h.adm.mono hX) (hm.mono hX) rfl (m3.mono hX)]
  have e2 : walkPot A.cubes (S.L ^ n) (A.gammaTailω Sb) (A.gammaTailK Sb r) q.2 (⟨Φ.U, Φ'.K, Φ'.ψ, Φ'.p⟩ : Quad (TT) N) f' =
      walkPot A.cubes (S.L ^ n) (A.gammaTailω Sb) (A.gammaTailK Sb r) q.2 Φ f' := tsum_congr fun ι => by
    have hX := Set.subset_inter ((dom_X_subset ι).trans h2) (A.gammaTailω Sb ι.1).X_sub_walkZone
    rw [A.seGammaTail Sb r hRX ι.1 Φ _ h.ok m2 (h.adm.mono hX) (hm.mono hX) rfl (m3.mono hX)]
  exact congrArg₂ (fun P P' : LBond (TT) → Mat => ntr (P c * P' c)) e1 e2

end Mean

/-! ### The functions `𝖤^ã` -/

variable {Λ : Finset (scaleGrid S (n + 1)).Idx} {Sb : Set (Bd S n)} {Pr : Type*} [NormedAddCommGroup Pr] [NormedSpace ℂ Pr] {𝓛 : Set Pr} {r CA t T₂ η : ℝ}
  {U : Config N (SequenceAverages.N0 (TT))} {w : Pr → QuadCoord hG (S := TT)} {f : Pr → LBond (TT) → Matrix (Fin N) (Fin N) ℂ}

variable {A} in
/-- **`prop:inner-pairs`(iii), (iv), (v), at representatives**: the function `𝖤^ã(X')` is the same for two systems, formed with sets `X₁, X₂ ⊃ X'`, if on
the part of `X'^{(r)}` in the zone of the walks the pair and the outer field of the first are the transforms by `u` of those of the second, and if the functions `𝐕°` correspond. The forms of the
second entries of the two pairs may differ. -/
theorem innerE_pair {Pr' : Type*} [NormedAddCommGroup Pr'] [NormedSpace ℂ Pr'] {𝓛' : Set Pr'} (hRX : 32 * S.L ≤ F.RX + 9) (hγr : 0 ≤ F.γr) (hSb : Sb ⊆ bStarO S n)
    (hle : G.carrier ≤ G.complexified) (hCA : 1 ≤ CA * ((S.L : ℝ) ^ S.mM) ^ (4 : ℕ)) {η' T₂' : ℝ} {X₁ X₂ X' : Finset (scaleGrid S (n + 1)).Idx}
    {U₂ : Config N (SequenceAverages.N0 (TT))} {w₂ : Pr' → QuadCoord hG (S := TT)} {f₂ : Pr' → LBond (TT) → Matrix (Fin N) (Fin N) ℂ}
    (h₁ : A.IsInnerSystem Sb r X₁ 𝓛 CA t T₂ η U w f) (h₂ : A.IsInnerSystem Sb r X₂ 𝓛' CA t T₂' η' U₂ w₂ f₂) (hX₁ : X' ⊆ X₁) (hX₂ : X' ⊆ X₂)
    {κ E₀ ε : ℝ} (ht : 0 < t) {V₁ : Finset (scaleGrid S n).Idx → Pr → Fd N S n → ℂ} {V₂ : Finset (scaleGrid S n).Idx → Pr' → Fd N S n → ℂ}
    (hP₁ : IsPot G Λ Sb 𝓛 κ E₀ ε (5 / 3 * t) (A.innerV Sb r X₁ U w f V₁))
    (hP₂ : IsPot G Λ Sb 𝓛' κ E₀ ε (5 / 3 * t) (A.innerV Sb r X₂ U₂ w₂ f₂ V₂))
    {u : Site (SequenceAverages.N0 (TT)) → (Matrix (Fin N) (Fin N) ℂ)ˣ} (hu : ∀ x, u x ∈ G.carrier) {l₁ : Pr} (hl₁ : l₁ ∈ 𝓛) {l₂ : Pr'}
    (hl₂ : l₂ ∈ 𝓛') (hO₁ : VOk G (pt hG U (w l₁))) (hO₂ : VOk G ((pt hG U₂ (w₂ l₂)).gauge u))
    (hU : ∀ μ x, x ∈ A.nearX Sb r X' ∩ walkZone A.hD F.RW → x + unit _ μ ∈ A.nearX Sb r X' ∩ walkZone A.hD F.RW → (pt hG U (w l₁)).U μ x = ((pt hG U₂ (w₂ l₂)).gauge u).U μ x)
    (hJ : JAgree (A.nearX Sb r X' ∩ walkZone A.hD F.RW) ((pt hG U₂ (w₂ l₂)).gauge u) (pt hG U (w l₁)))
    (hf : ∀ c, cm c ∈ A.nearX Sb r X' ∩ walkZone A.hD F.RW → f l₁ c = Ad (u (cm c)) (f₂ l₂ c))
    (hV : ∀ Y, CoreLean.WalkFamilies.Meets Λ Y → coarseSet S hj Y ⊆ X' → ∀ B ∈ SmallFd G (S₀ S n Sb Y) (5 / 3 * t),
      V₁ Y l₁ (RelativeAverage.AdF (u ∘ SFCov.ups (hS S) S.mT S.k n) B) = V₂ Y l₂ B) :
    A.innerE Sb r X₁ U w f ht hP₁ l₁ X' = A.innerE Sb r X₂ U₂ w₂ f₂ ht hP₂ l₂ X' := by
  have hr1 := A.r1_of (α := 1 / 4) (δ := F.δI) (by linarith only [F.δI_pos])
  have hq₁ := (h₁.adm_one hCA hl₁).mono (Zm_mono A hX₁)
  have hq₂ := (h₂.adm_one hCA hl₂).mono (Zm_mono A hX₂)
  -- the two quadruples represent the same pair on the sets which are read
  have hsame : ∀ D ⊆ A.nearX Sb r X', Admissible A.hD F.RW (F.dom G γ (T := TT) n (hM := A.hM) (hR := A.hR)) D (pt hG U (w l₁)) →
      Admissible A.hD F.RW (F.dom G γ (T := TT) n (hM := A.hM) (hR := A.hR)) D (pt hG U₂ (w₂ l₂)) →
        A.SameOn (D ∩ walkZone A.hD F.RW) ((pt hG U₂ (w₂ l₂)).gauge u) (pt hG U (w l₁)) := fun D hD ha₁ ha₂ =>
    ⟨hO₂, hO₁, (admissible_QGamXT_gauge hG hle hu ha₂).mono Set.inter_subset_left, ha₁.mono Set.inter_subset_left,
      fun μ x h1 h2 => hU μ x ⟨hD h1.1, h1.2⟩ ⟨hD h2.1, h2.2⟩, hJ.mono (Set.inter_subset_inter_left _ hD)⟩
  refine A.Em_gauge hu hle hSb (by positivity) (potData ht hP₁) (potData ht hP₂) (fun b Y _ v hv => ?_) (fun Y hY hYX B hB => ?_) hq₂
    ((hsame _ subset_union_left hq₁ hq₂).sameOps hRX) fun b hb h1 h2 => ?_
  · show (if ‖Ad v Y‖ < t then (1 : ℝ) else 0) = if ‖Y‖ < t then 1 else 0
    rw [GaugeGroup.opNorm_Ad hv]
  · have hYs := A.cubeSet_subset_Zm hYX
    have hsub : cubeSet A.cubes Y ⊆ A.nearX Sb r X' := hYs.trans subset_union_left
    show V₁ Y l₁ _ + A.tailV Sb r X₁ U w f Y l₁ _ = V₂ Y l₂ B + A.tailV Sb r X₂ U₂ w₂ f₂ Y l₂ B
    rw [hV Y hY hYX B hB]
    refine congrArg (V₂ Y l₂ B + ·) ((ite_eq_left (hYX.trans hX₁)).trans (Eq.trans ?_ (ite_eq_left (hYX.trans hX₂)).symm))
    refine (SameOn.tailPot A hRX hγr hSb (hsame _ hsub (hq₁.mono hYs) (hq₂.mono hYs)) (fun c _ => A.lif_AdF u B c) fun c hc => hf c ⟨hsub hc.1, hc.2⟩).trans ?_
    exact A.tailPot_gauge hγr hSb (hq₂.mono hYs) u (fun x => hle (hu x)) (admissible_QGamXT_gauge hG hle hu (hq₂.mono hYs)) _
  · by_cases hb' : b ∈ A.actIn Sb r X'
    swap
    · -- the mean reads no outer field at `b`
      have h0 : ∀ Z, b ∉ A.actIn Sb r Z := fun Z hZ => hb' ⟨⟨hb, h1, h2⟩, hZ.2⟩
      show A.meanFd Sb r X₂ _ _ b.1 b.2 ∈ G.lieC ∧ A.meanFd Sb r X₁ _ _ b.1 b.2 = Ad _ (A.meanFd Sb r X₂ _ _ b.1 b.2)
      rw [show A.meanFd Sb r X₂ (pt hG U₂ (w₂ l₂)) (f₂ l₂) b.1 b.2 = 0 from ite_eq_right (h0 X₂),
        show A.meanFd Sb r X₁ (pt hG U (w l₁)) (f l₁) b.1 b.2 = 0 from ite_eq_right (h0 X₁)]
      exact ⟨G.lie_subset_lieC G.zero_mem_lie, (map_zero (RelativeAverage.AdL _)).symm⟩
    rcases A.meanFd_cases (r := r) hSb X₂ (pt hG U₂ (w₂ l₂)) (f₂ l₂) b with ⟨hb₂, c, hc, e₂⟩ | ⟨hb₂, -⟩
    · have e₁ : A.meanFd Sb r X₁ (pt hG U (w l₁)) (f l₁) b.1 b.2 = A.localMean Sb r (pt hG U (w l₁)) (f l₁) c :=
        (ite_eq_left (actIn_mono hX₁ hb')).trans (A.unl_of_key _ hc)
      have a₁ := h₁.adm_mean l₁ hl₁ b (actIn_mono hX₁ hb') c hc
      have a₂ := h₂.adm_mean l₂ hl₂ b hb₂ c hc
      have hsub : nearSet r F.RW (cm c) ⊆ A.nearX Sb r X' := fun x hx => Or.inr ⟨b, hb', c, hc, hx⟩
      have h3 : cm c = SFCov.ups (hS S) S.mT S.k n b.2 := by
        show BlockFormDirichlet.LayerBump.initialFine (TT) c = _
        rw [← ups_crd_row S n mw hmw hC (Nat.lt_of_succ_le hj) c (congrArg (fun p => p.1) hc).symm,
          ← show levelPoint S n b.2 = c.1.2.1 from congrArg (fun p => p.2.1) hc]
        exact congrArg _ (RetainedInteriorStraddling.levelCoordinates S (Nat.lt_of_succ_le hj).le b.2)
      show A.meanFd Sb r X₂ _ _ b.1 b.2 ∈ G.lieC ∧ A.meanFd Sb r X₁ _ _ b.1 b.2 = Ad _ (A.meanFd Sb r X₂ _ _ b.1 b.2)
      rw [e₁, e₂, ← h3]
      refine ⟨(A.localMean_mem hγr hSb hr1 a₂).1 (h₂.f_lie l₂ hl₂), ?_⟩
      exact (SameOn.localMean A hRX hγr hSb hr1 (hsame _ hsub a₁ a₂) fun c' hc' => hf c' ⟨hsub hc'.1, hc'.2⟩).trans
        (A.localMean_gauge hγr hSb hr1 a₂ u (fun x => hle (hu x)) (admissible_QGamXT_gauge hG hle hu a₂) (f₂ l₂))
    · exact absurd (actIn_mono hX₂ hb') hb₂

end ActStep

end WalkFamilies
end CoreLean

end
