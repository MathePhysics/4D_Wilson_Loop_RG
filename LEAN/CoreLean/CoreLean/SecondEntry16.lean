module

public import CoreLean.SOWFamilies
public import CoreLean.SecondEntry14
public import CoreLean.SecondEntry15

@[expose] public section

/-! # `lem:second-entry`, SE16: `lem:minimiser-walks`(i), (ii) and `lem:second-operator-walks`

* `SEProper.prodK`, `SEProper.serK`: the linked products and the series along the chains (the operations (1), (2)).
* `seProper_deltaTerm`: the terms `Δ^{(2)}_κ` of the operation (3), formed from `𝒯_κ(q)𝔰_𝐉` as the currents
  (`seProper_jTerm`).
* The families of `SOWFamilies`: `G` at the reset quadruple, `G_π`, `G_π - G`, `W_π`, `Y`, `(Y + 𝒵)^{-1}`,
  `(QG_πQ^* + 𝒵)^{-1}`, the terms `𝒯_κ` and `Δ^{(2)}_κ`, the products of `lem:minimiser-walks`(i), (ii), and the families
  `C`, `A`, `B`, `D`, `E`, `𝒵`, `I`, `T₃`, `G̃` of `lem:second-operator-walks`.
-/

open Set
open scoped Matrix.Norms.L2Operator Classical

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal SFBounds BlockFormDirichlet WalkBridge PartitionUnity
  SequenceOperators CompressedInverse RetainedUnit ConcretePairing MultiscaleAverages RetainedGauge GridMaps

variable {N : ℕ} [NeZero N] {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}

section Generic

variable {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} [Fact (S.IsWide ΩD)] {RW : ℕ}
  {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)} {Ok : Quad S N → Prop}
  {E₁ E₂ E₃ : Type*} [TopologicalSpace E₁] [AddCommMonoid E₁] [Module ℂ E₁] [TopologicalSpace E₂]
  [AddCommMonoid E₂] [Module ℂ E₂] [TopologicalSpace E₃] [AddCommMonoid E₃] [Module ℂ E₃]

omit [NeZero N] in
/-- **Linked products.** -/
theorem SEProper.prodK {I J : Type} {ω : I → RWalk hD RW} {ω' : J → RWalk hD RW} {K : I → Quad S N → E₂ →L[ℂ] E₃}
    {K' : J → Quad S N → E₁ →L[ℂ] E₂} (h : SEProper 𝔔 Ok ω K) (h' : SEProper 𝔔 Ok ω' K') :
    SEProper 𝔔 Ok (prodW ω ω') (prodK (ω := ω) (ω' := ω') K K') :=
  SEProper.product h h' (prodW ω ω') (prodW_cubes ω ω')

omit [NeZero N] in
/-- **The series along the chains.** -/
theorem SEProper.serK {I : Type} {ω : I → RWalk hD RW} {R : I → Quad S N → E₁ →L[ℂ] E₁}
    (h : SEProper 𝔔 Ok ω R) : SEProper 𝔔 Ok (serW ω) (serK (ω := ω) R) :=
  SEProper.chains h (serW ω) (serW_cubes ω)

/-- **The terms `Δ^{(2)}_κ`** have the property (i) when `𝒯_κ` has it and reads the source through its `1`-form on the
last cube. -/
theorem seProper_deltaTerm {J : Type} {ωT : J → RWalk hD RW}
    {KT : J → Quad S N → (Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) ×
      Form1 N (SequenceAverages.N0 S)) →L[ℂ] (LBond S → Matrix (Fin N) (Fin N) ℂ)}
    (hT : SEProper 𝔔 Ok ωT KT) (hR : SEReads ωT KT) :
    SEProper 𝔔 Ok (fun t => (ωT t).double) (fun t Φ => deltaTerm (ωT t) (KT t) Φ) := by
  intro t Φ Φ' hO hO' hΦ hΦ' hU hJ
  simp only [RWalk.double_X] at hΦ hΦ' hJ
  have hlast : enl (ωT t).last.1 ((ωT t).last.2 + 9) ⊆ (ωT t).X := fun y hy =>
    mem_iUnion₂.mpr ⟨(ωT t).last, List.getLast_mem _, hy⟩
  have hJx : ∀ ν x, x ∈ enl (ωT t).last.1 0 → Φ'.J ν x = Φ.J ν x := fun ν x hx =>
    JAgree.near (r := 0) ((enl_mono _ (by omega)).trans hlast) hJ (Or.inl hx)
  have hE : ∀ y : Site (SequenceAverages.N0 S), y ∈ enl (ωT t).last.1 1 →
      y ∈ enl (ωT t).last.1 ((ωT t).last.2 + 4) := fun y hy => enl_mono _ (by omega) hy
  have hst : ∀ (ν : Fin 4) x, x ∈ enl (ωT t).last.1 0 →
      x ∈ enl (ωT t).last.1 ((ωT t).last.2 + 4) ∧ x + unit _ ν ∈ enl (ωT t).last.1 ((ωT t).last.2 + 4) ∧
        ∀ μ, x - unit _ μ ∈ enl (ωT t).last.1 ((ωT t).last.2 + 4) := fun ν x hx =>
    ⟨hE _ (enl_mono _ (by omega) hx), hE _ (enl_of_dinf hx ((dinf_add_unit x ν).trans (by norm_num))),
      fun μ => hE _ (enl_of_dinf hx ((dinf_sub_unit_le x μ).trans (by norm_num)))⟩
  have hread : KT t Φ (secondRest (enl (ωT t).last.1 ((ωT t).last.2 + 4)) Φ') =
      KT t Φ (secondRest (enl (ωT t).last.1 ((ωT t).last.2 + 4)) Φ) := by
    refine hR t Φ _ _ fun ν x hx => ?_
    obtain ⟨h1, h2, h3⟩ := hst ν x hx
    have e' := fSource_secondRest Φ' ν h1 h2 h3
    rw [hU] at e'
    rw [e', hJx ν x hx, fSource_secondRest Φ ν h1 h2 h3]
  show LinearMap.toContinuousLinearMap (delta2w Φ'.U (KT t Φ' (secondRest (enl (ωT t).last.1 ((ωT t).last.2 + 4)) Φ'))) =
    LinearMap.toContinuousLinearMap (delta2w Φ.U (KT t Φ (secondRest (enl (ωT t).last.1 ((ωT t).last.2 + 4)) Φ)))
  rw [hU, hT t Φ Φ' hO hO' hΦ hΦ' hU hJ, hread]

end Generic

section Families

variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)]
  {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM) (GG : GaugeGroup N) (hG : GG.LieInput)
  {RW : ℕ} (hRW : 2 ≤ RW) {RX : ℕ} (hRXW : RX ≤ RW) (γb : ℝ)
  (𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N))

lemma uonly_tKG : UOnly' (tKG hme heM hD GG hG) := UOnly'.of_reset fun _ _ => rfl

lemma uonly_tKY : UOnly' (tKY hme heM hD GG hG hRW hRXW γb) :=
  uonly_biPK hG hRXW γb (by uonly2)

theorem seProper_tKP : SEProper 𝔔 (VOk GG) (tωP hD RW hRW) (tKP hme heM hD GG hG RW hRW) :=
  SEProper.lwKU (seProper_lwR hme heM hG 𝔔 hRW) (SEProper.of_U _ _ (uonly_gwsK hme heM hD GG hG RW hRW))

theorem seProper_tKPd : SEProper 𝔔 (VOk GG) (tωPd hD RW hRW) (tKPd hme heM hD GG hG RW hRW) :=
  SEProper.lwKP (seProper_lwR hme heM hG 𝔔 hRW) (SEProper.of_U _ _ (uonly_gwsK hme heM hD GG hG RW hRW))

theorem seProper_tKW : SEProper 𝔔 (VOk GG) (tωW hD RW hRW) (tKW hme heM hD GG hG RW hRW) :=
  SEProper.lwKU (seProper_lwR hme heM hG 𝔔 hRW) (SEProper.of_U _ _ (uonly_dwTK hme heM hD GG hG RW hRW))

theorem seReads_tKW : SEReads (tωW hD RW hRW) (tKW hme heM hD GG hG RW hRW) :=
  SEReads.lwKU _ _ (seReads_dwTK hme heM hG hRW)

theorem seProper_tKM : SEProper 𝔔 (VOk GG) (tωM hD hRW hRXW) (tKM hme heM hD GG hG hRW hRXW γb) :=
  SEProper.pbK (SEProper.of_U _ _ (uonly_tKY hD hme heM GG hG hRW hRXW γb))
    (SEProper.trip3 (SEProper.of_U _ _ (uonly_mwKQ hD)) (seProper_tKPd hD hme heM GG hG hRW 𝔔)
      (SEProper.of_U _ _ (uonly_mwKQs hD)))

theorem seProper_tKTm : SEProper 𝔔 (VOk GG) (tωTm hD hRW hRXW) (tKTm hme heM hD GG hG hRW hRXW γb) :=
  SEProper.trip3 (seProper_tKM hD hme heM GG hG hRW hRXW γb 𝔔) (SEProper.of_U _ _ (uonly_mwKQ hD))
    (seProper_tKW hD hme heM GG hG hRW 𝔔)

theorem seReads_tKTm : SEReads (tωTm hD hRW hRXW) (tKTm hme heM hD GG hG hRW hRXW γb) :=
  SEReads.trip3 _ _ (seReads_tKW hD hme heM GG hG hRW)

theorem seProper_tKΔ : SEProper 𝔔 (VOk GG) (tωΔ hD hRW hRXW) (tKΔ hme heM hD GG hG hRW hRXW γb) :=
  seProper_deltaTerm (seProper_tKTm hD hme heM GG hG hRW hRXW γb 𝔔) (seReads_tKTm hD hme heM GG hG hRW hRXW γb)

/-- **`lem:minimiser-walks`(i)**: `G_π·Q^*h̄²·(QG_πQ^* + 𝒵)^{-1}`. -/
theorem seProper_tKH : SEProper 𝔔 (VOk GG) (trip3W (tωP hD RW hRW) (walkZ hD RW) (tωM hD hRW hRXW))
    (tKH hme heM hD GG hG hRW hRXW γb) :=
  SEProper.trip3 (seProper_tKP hD hme heM GG hG hRW 𝔔) (SEProper.of_U _ _ (uonly_mwKQs hD))
    (seProper_tKM hD hme heM GG hG hRW hRXW γb 𝔔)

/-- **`lem:minimiser-walks`(ii)**: `G·Q^*h̄²·(Y + 𝒵)^{-1}`. -/
theorem seProper_tKH0 : SEProper 𝔔 (VOk GG) (trip3W (tωG hD hRW) (walkZ hD RW) (tωY hD hRW hRXW))
    (tKH0 hme heM hD GG hG hRW hRXW γb) :=
  SEProper.trip3 (SEProper.of_U _ _ (uonly_tKG hD hme heM GG hG)) (SEProper.of_U _ _ (uonly_mwKQs hD))
    (SEProper.of_U _ _ (uonly_tKY hD hme heM GG hG hRW hRXW γb))

theorem seProper_tKC : SEProper 𝔔 (VOk GG) (tωC hD hRW hRXW) (tKC hme heM hD GG hG hRW hRXW γb) :=
  SEProper.serK (SEProper.prodK (SEProper.of_U _ _ (uonly_tKG hD hme heM GG hG))
    (seProper_tKΔ hD hme heM GG hG hRW hRXW γb 𝔔))

theorem seProper_tKA : SEProper 𝔔 (VOk GG) (tωA hD hRW hRXW) (tKA hme heM hD GG hG hRW hRXW γb) :=
  SEProper.prodK (seProper_tKC hD hme heM GG hG hRW hRXW γb 𝔔) (SEProper.of_U _ _ (uonly_tKG hD hme heM GG hG))

theorem seProper_tKB : SEProper 𝔔 (VOk GG) (tωB hD hRW hRXW) (tKB hme heM hD GG hG hRW hRXW γb) :=
  (SEProper.of_U _ _ (uonly_tKG hD hme heM GG hG)).sumElim (seProper_tKA hD hme heM GG hG hRW hRXW γb 𝔔)

theorem seProper_tKD : SEProper 𝔔 (VOk GG) (tωD hD hRW hRXW) (tKD hme heM hD GG hG hRW hRXW γb) :=
  SEProper.prodK (seProper_tKC hD hme heM GG hG hRW hRXW γb 𝔔)
    (SEProper.of_U _ _ (uonly_dwTK hme heM hD GG hG RW hRW))

theorem seProper_tKE : SEProper 𝔔 (VOk GG) (tωE hD hRW hRXW) (tKE hme heM hD GG hG hRW hRXW γb) :=
  (SEProper.of_U _ _ (uonly_dwTK hme heM hD GG hG RW hRW)).sumElim (seProper_tKD hD hme heM GG hG hRW hRXW γb 𝔔)

theorem seProper_tKZ : SEProper 𝔔 (VOk GG) (tωZ hD hRW hRXW) (tKZ hme heM hD GG hG hRW hRXW γb) :=
  SEProper.trip3 (SEProper.of_U _ _ (uonly_mwKQ hD)) (seProper_tKA hD hme heM GG hG hRW hRXW γb 𝔔)
    (SEProper.of_U _ _ (uonly_mwKQs hD))

theorem seProper_tKI : SEProper 𝔔 (VOk GG) (tωI hD hRW hRXW) (tKI hme heM hD GG hG hRW hRXW γb) :=
  SEProper.pbK (SEProper.of_U _ _ (uonly_tKY hD hme heM GG hG hRW hRXW γb)) (seProper_tKZ hD hme heM GG hG hRW hRXW γb 𝔔)

theorem seProper_tKT3 : SEProper 𝔔 (VOk GG) (tωT3 hD hRW hRXW) (tKT3 hme heM hD GG hG hRW hRXW γb) :=
  SEProper.prodK (SEProper.of_U _ _ (uonly_mwKQs hD))
    (SEProper.prodK (seProper_tKI hD hme heM GG hG hRW hRXW γb 𝔔)
      (SEProper.prodK (SEProper.of_U _ _ (uonly_mwKQ hD)) (seProper_tKE hD hme heM GG hG hRW hRXW γb 𝔔)))

/-- **`G̃` of `lem:second-operator-walks`.** -/
theorem seProper_tKGt : SEProper 𝔔 (VOk GG) (tωGt hD hRW hRXW) (tKGt hme heM hD GG hG hRW hRXW γb) :=
  (seProper_tKE hD hme heM GG hG hRW hRXW γb 𝔔).sumElim
    (SEProper.neg (SEProper.prodK (seProper_tKB hD hme heM GG hG hRW hRXW γb 𝔔)
      (seProper_tKT3 hD hme heM GG hG hRW hRXW γb 𝔔)))

end Families

end WalkFamilies
end CoreLean
