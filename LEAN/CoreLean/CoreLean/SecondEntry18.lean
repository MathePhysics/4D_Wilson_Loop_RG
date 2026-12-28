module

public import CoreLean.UnitInverseIV6
public import CoreLean.UFW2b
public import CoreLean.SecondEntry17

@[expose] public section

/-! # `lem:second-entry`, SE18: `lem:unit-inverse-walks` and `lem:unit-form-walks`(i)

* `seGam_gamU`, `seProper_uipK`: the local inverse `Γ''_□(x)` of `lem:unit-inverse-walks` is defined at the quadruples
  admissible on `□̃^{R_W+9}` as the inverse of the compression of the sum of the terms of walks in `□̃^{K_Γ}`; for the
  cubes `(□, R_W)` of a walk, both quadruples are admissible there, and with `K_Γ ≤ R_W + 9` these terms are terms of
  walks in the set of the walk. So the family of the parametrix of a proper family is proper.
* `seProper_ufwKM`, `seProper_ufwK`: the terms `1_S π 𝒞^T_□ 𝒦_ι 𝒞^U_□' 1_S` of `lem:unit-form-walks`(i), with `𝒦` the
  family of `(Y + 𝒵)^{-1}` and of `ĝ - 1` (which read the configuration only through `V_q(𝐔)`).
-/

open Set
open scoped Matrix.Norms.L2Operator Classical

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal SFBounds BlockFormDirichlet WalkBridge PartitionUnity
  SequenceOperators CompressedInverse RetainedUnit ConcretePairing MultiscaleAverages RetainedGauge GridMaps

variable {N : ℕ} [NeZero N]

section UIP

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
  {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} [Fact (S.IsWide ΩD)] {RW : ℕ}
  {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)} {Ok : Quad S N → Prop}
  {G : GaugeGroup N} (hG : G.LieInput)

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

omit [NeZero N] in
/-- Products along a list of factors which agree termwise. -/
lemma foldr_comp_congr {α E : Type*} [TopologicalSpace E] [AddCommMonoid E] [Module ℂ E] {f g : α → E →L[ℂ] E}
    (l : List α) (h : ∀ a ∈ l, f a = g a) :
    l.foldr (fun a T => (f a).comp T) (ContinuousLinearMap.id ℂ E) =
      l.foldr (fun a T => (g a).comp T) (ContinuousLinearMap.id ℂ E) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.foldr_cons]
    rw [h a List.mem_cons_self, ih fun b hb => h b (List.mem_cons_of_mem _ hb)]

/-- **`Γ''_□(x)` of a proper family** is the same at two quadruples admissible and related on a set containing
`□̃^{R_W+9}`, when `K_Γ ≤ R_W + 9`. -/
lemma seGam_gamU {I : Type} {K : I → Quad S N → (LBond S → Mat) →L[ℂ] (LBond S → Mat)} {ω : I → RWalk hD RW}
    (hK : SEProper 𝔔 Ok ω K) {KΓ : ℕ} (hKW : KΓ ≤ RW + 9) (Sbs : Set (LBond S)) (x : ℝ)
    {Y : Set (Site (SequenceAverages.N0 S))} {sq : Cube S hM hR} (hsq : enl sq (RW + 9) ⊆ Y) {Φ Φ' : Quad S N}
    (hO : Ok Φ) (hO' : Ok Φ') (hΦ : Admissible hD RW 𝔔 Y Φ) (hΦ' : Admissible hD RW 𝔔 Y Φ') (hU : Φ'.U = Φ.U)
    (hJ : JAgree Y Φ Φ') :
    gamU (hD := hD) (RW := RW) 𝔔 RW (SsqU hD) (FAU hG hD K ω KΓ Sbs (SsqU hD) x) sq Φ' =
      gamU (hD := hD) (RW := RW) 𝔔 RW (SsqU hD) (FAU hG hD K ω KΓ Sbs (SsqU hD) x) sq Φ := by
  have eK : ∀ ι : {ι | (ω ι).X ⊆ enl sq KΓ}, K ι.1 Φ' = K ι.1 Φ := fun ι => by
    have hX : (ω ι.1).X ⊆ Y := ι.2.trans ((enl_mono sq hKW).trans hsq)
    exact hK ι.1 Φ Φ' hO hO' (seAdm_mono hX hΦ) (seAdm_mono hX hΦ') hU (hJ.mono hX)
  have hF : FAU hG hD K ω KΓ Sbs (SsqU hD) x sq Φ' = FAU hG hD K ω KΓ Sbs (SsqU hD) x sq Φ := by
    unfold FAU
    rw [tsum_congr eK]
  unfold gamU
  rw [if_pos (seAdm_mono hsq hΦ'), if_pos (seAdm_mono hsq hΦ), hF]

/-- **The family of the parametrix of `lem:unit-inverse-walks` of a proper family is proper.** -/
theorem seProper_uipK {I : Type} {K : I → Quad S N → (LBond S → Mat) →L[ℂ] (LBond S → Mat)}
    {ω : I → RWalk hD RW} (hK : SEProper 𝔔 Ok ω K) {KΓ : ℕ} (hKW : KΓ ≤ RW + 9) (Sbs : Set (LBond S)) (x : ℝ) :
    SEProper 𝔔 Ok (uipW hD ω KΓ) (uipK hG hD 𝔔 K ω KΓ Sbs x) := by
  intro w Φ Φ' hO hO' hΦ hΦ' hU hJ
  have c1 : (w.1.1.1, RW) ∈ (uipW hD ω KΓ w).cubes := List.mem_append_left _ (List.mem_singleton_self _)
  have cK : ∀ k ∈ w.1.2, ∀ c ∈ (uipWT hD ω KΓ k).cubes, c ∈ (uipW hD ω KΓ w).cubes := fun k hk c hc =>
    List.mem_append_right _ (List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨k, hk, rfl⟩, hc⟩)
  have eG : ∀ sq : Cube S hM hR, (sq, RW) ∈ (uipW hD ω KΓ w).cubes →
      gamU (hD := hD) (RW := RW) 𝔔 RW (SsqU hD) (FAU hG hD K ω KΓ Sbs (SsqU hD) x) sq Φ' =
        gamU (hD := hD) (RW := RW) 𝔔 RW (SsqU hD) (FAU hG hD K ω KΓ Sbs (SsqU hD) x) sq Φ := fun sq hc =>
    seGam_gamU hG hK hKW Sbs x (RWalk.enl_sub_X _ hc le_rfl) hO hO' hΦ hΦ' hU hJ
  have hk : ∀ k ∈ w.1.2, termA hG hD K Sbs k.1.1 Φ' = termA hG hD K Sbs k.1.1 Φ ∧
      gamU (hD := hD) (RW := RW) 𝔔 RW (SsqU hD) (FAU hG hD K ω KΓ Sbs (SsqU hD) x) k.1.2.1.1 Φ' =
        gamU (hD := hD) (RW := RW) 𝔔 RW (SsqU hD) (FAU hG hD K ω KΓ Sbs (SsqU hD) x) k.1.2.1.1 Φ := by
    intro k hkm
    have hcubes := errW_cubes (Sum.elim ω (walkZ hD RW)) (fun sq => {ι | (Sum.elim ω (walkZ hD RW) ι).X ⊆ enl sq KΓ})
      RW (uipW1 hD RW) (fun _ => rfl) k
    refine ⟨?_, eG _ (cK k hkm _ (by rw [hcubes]; exact List.mem_append_right _ (List.mem_singleton_self _)))⟩
    have hX : (Sum.elim ω (walkZ hD RW) k.1.1).X ⊆ (uipW hD ω KΓ w).X := RWalk.X_mono_cubes fun c hc =>
      cK k hkm c (by rw [hcubes]; exact List.mem_append_left _ hc)
    rcases hι : k.1.1 with ι | q
    · rw [hι] at hX
      have e := hK ι Φ Φ' hO hO' (seAdm_mono hX hΦ) (seAdm_mono hX hΦ') hU (hJ.mono hX)
      simp only [termA, Sum.elim_inl, e]
    · rfl
  have key : ∀ l : List (ErrIdx (Sum.elim ω (walkZ hD RW))
      (fun sq => {ι | (Sum.elim ω (walkZ hD RW) ι).X ⊆ enl sq KΓ}) RW), (∀ k ∈ l, k ∈ w.1.2) →
      l.foldr (fun k T => ((errOp (termA hG hD K Sbs k.1.1 Φ') (fun c => hWDir S hM hR hD k.1.2.1.1 (cm c))
          (SsqU hD k.1.2.1.1) k.1.2.2).comp
        ((gamU (hD := hD) (RW := RW) 𝔔 RW (SsqU hD) (FAU hG hD K ω KΓ Sbs (SsqU hD) x) k.1.2.1.1 Φ').comp
          (hMul (fun c => hWDir S hM hR hD k.1.2.1.1 (cm c))))).comp T) (ContinuousLinearMap.id ℂ _) =
      l.foldr (fun k T => ((errOp (termA hG hD K Sbs k.1.1 Φ) (fun c => hWDir S hM hR hD k.1.2.1.1 (cm c))
          (SsqU hD k.1.2.1.1) k.1.2.2).comp
        ((gamU (hD := hD) (RW := RW) 𝔔 RW (SsqU hD) (FAU hG hD K ω KΓ Sbs (SsqU hD) x) k.1.2.1.1 Φ).comp
          (hMul (fun c => hWDir S hM hR hD k.1.2.1.1 (cm c))))).comp T) (ContinuousLinearMap.id ℂ _) := by
    intro l hl
    refine foldr_comp_congr l fun a ha => ?_
    obtain ⟨hA, hG'⟩ := hk a (hl a ha)
    rw [hA, hG']
  show ((hMul (fun c => hWDir S hM hR hD w.1.1.1 (cm c))).comp
      ((gamU (hD := hD) (RW := RW) 𝔔 RW (SsqU hD) (FAU hG hD K ω KΓ Sbs (SsqU hD) x) w.1.1.1 Φ').comp
        (hMul (fun c => hWDir S hM hR hD w.1.1.1 (cm c))))).comp _ =
    ((hMul (fun c => hWDir S hM hR hD w.1.1.1 (cm c))).comp
      ((gamU (hD := hD) (RW := RW) 𝔔 RW (SsqU hD) (FAU hG hD K ω KΓ Sbs (SsqU hD) x) w.1.1.1 Φ).comp
        (hMul (fun c => hWDir S hM hR hD w.1.1.1 (cm c))))).comp _
  rw [eG _ c1, key w.1.2 fun k hk => hk]

end UIP

section UFW

variable {S : SeqDom} {n mw : ℕ} {hmw : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw}
  {hM : 12 ≤ (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM}
  {hR : 12 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R}
  {ΩD : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))} {hD : GridDirichlet (walkSeq S n mw hmw hC) hM hR ΩD} [Fact (S.IsWide ΩD)] {RW RX : ℕ}
  {𝔔 : DomFamily (S := walkSeq S n mw hmw hC) (hM := hM) (hR := hR) (N := N)}
  {Ok : Quad (walkSeq S n mw hmw hC) N → Prop} {G : GaugeGroup N} (hG : G.LieInput)

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The family `𝒦` of `lem:unit-form-walks`(i)** (the block inverse and `ĝ - 1`) is proper. -/
theorem seProper_ufwKM (hRXW : RX ≤ RW) (γb : ℝ) (hRX : 32 * (walkSeq S n mw hmw hC).L ≤ RX + 9) {J : Type}
    {ωY : J → RWalk hD RW}
    {KY : J → Quad (walkSeq S n mw hmw hC) N → (LBond (walkSeq S n mw hmw hC) → Mat) →L[ℂ]
      (LBond (walkSeq S n mw hmw hC) → Mat)}
    (hY : SEProper 𝔔 Ok ωY KY) :
    SEProper 𝔔 Ok (Sum.elim (biPW hD hRXW ωY) (walkZ hD RW)) (ufwKM hG hD hRXW γb ωY KY) := by
  refine SEProper.sumElim ?_ (SEProper.of_U _ _ fun q Φ Φ' hU => ?_)
  · exact SEProper.comp_left (SEProper.comp_right (seProper_biPK hG hRXW γb hRX hY) _) _
  · have hV : RetainedUnit.Vq (hS S) S.mT S.k Φ'.U n = RetainedUnit.Vq (hS S) S.mT S.k Φ.U n := by rw [hU]
    show (hMul (hsq hD q.1)).comp (ghat S n (RetainedUnit.Vq (hS S) S.mT S.k Φ'.U n) - restrS S n (bO S n)) =
      (hMul (hsq hD q.1)).comp (ghat S n (RetainedUnit.Vq (hS S) S.mT S.k Φ.U n) - restrS S n (bO S n))
    rw [hV]

/-- **The family of `lem:unit-form-walks`(i)** is proper. -/
theorem seProper_ufwK (hRXW : RX ≤ RW) (γb : ℝ) (hRX : 32 * (walkSeq S n mw hmw hC).L ≤ RX + 9) {J : Type}
    {ωY : J → RWalk hD RW}
    {KY : J → Quad (walkSeq S n mw hmw hC) N → (LBond (walkSeq S n mw hmw hC) → Mat) →L[ℂ]
      (LBond (walkSeq S n mw hmw hC) → Mat)}
    (hY : SEProper 𝔔 Ok ωY KY) (Sb : Set (Fin 4 × Site (nn (hS S) S.mT S.k n))) :
    SEProper 𝔔 Ok (ufwW hD hRXW ωY) (ufwK hG hD hRXW γb ωY KY Sb) := by
  intro ι Φ Φ' hO hO' hΦ hΦ' hU hJ
  have hX : (Sum.elim (biPW hD hRXW ωY) (walkZ hD RW) ι.1.2.1.1).X ⊆ (ufwW hD hRXW ωY ι).X := by
    show _ ⊆ (prodW (walkZ hD RW) (prodW (Sum.elim (biPW hD hRXW ωY) (walkZ hD RW)) (walkZ hD RW)) ι).X
    rw [prodW_X, prodW_X]
    exact subset_union_left.trans subset_union_right
  have hM' := seProper_ufwKM hG hRXW γb hRX hY ι.1.2.1.1 Φ Φ' hO hO' (seAdm_mono hX hΦ) (seAdm_mono hX hΦ') hU
    (hJ.mono hX)
  have hV : RetainedUnit.Vq (hS S) S.mT S.k Φ'.U n = RetainedUnit.Vq (hS S) S.mT S.k Φ.U n := by rw [hU]
  show ((restrS S n Sb).comp (projD hG (walkSeq S n mw hmw hC))).comp
      ((((hMul (hsq hD ι.1.1.1)).comp (chatT S n (RetainedUnit.Vq (hS S) S.mT S.k Φ'.U n))).comp
        ((ufwKM hG hD hRXW γb ωY KY ι.1.2.1.1 Φ').comp ((hMul (hsq hD ι.1.2.1.2.1)).comp
          (chat S n (RetainedUnit.Vq (hS S) S.mT S.k Φ'.U n))))).comp (restrS S n Sb)) =
    ((restrS S n Sb).comp (projD hG (walkSeq S n mw hmw hC))).comp
      ((((hMul (hsq hD ι.1.1.1)).comp (chatT S n (RetainedUnit.Vq (hS S) S.mT S.k Φ.U n))).comp
        ((ufwKM hG hD hRXW γb ωY KY ι.1.2.1.1 Φ).comp ((hMul (hsq hD ι.1.2.1.2.1)).comp
          (chat S n (RetainedUnit.Vq (hS S) S.mT S.k Φ.U n))))).comp (restrS S n Sb))
  rw [hV, hM']

end UFW

end WalkFamilies
end CoreLean
