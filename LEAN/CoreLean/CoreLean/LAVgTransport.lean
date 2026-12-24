module

public import CoreLean.LACubeTQTransport
public import CoreLean.LAStepTerms
public import CoreLean.RemRowsGauge
public import CoreLean.LAStepEquiv
public import CoreLean.LAVgGauge

@[expose] public section

/-! # The gauge-fixing part `𝐕_g(Y)` under a grid map

BALABAN_CORE.tex, proof of `prop:localised-action`(ii): `𝐕'_g(τ(Y); τ_*q, τ_*A) = 𝐕_g(Y; q, A)` (`VgQ_transport`). The cube
terms are indexed by the cubes `□` of the step with `Y_c(□) ⊆ Y`, carried onto those of the image by `stepCubesEquiv`, and
the gauge-fixing terms by the sites of `Γ_{n+1}` with the union `Y`, carried by `ySitesEquiv`; the gauge-fixing terms
correspond by `gaugeY_term_transport`, and the cube terms by the hypothesis `hstep` (from `stepTerm_transport`). The two
expansions agree with their second-order parts by `Vg_transport` (`T2_comp`), given the analyticity at `0` of the terms of
the second setting. The filters of the two definitions differ in their decidability instances only
(`filterBridge`, `filterBridge₂`).
* `filterBridge`, `filterBridge₂`, `VgQ_transport`. -/

open Set Filter Topology
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies SequenceAverages RetainedSmallField SequenceIndex LatticePaths StepCubes RetainedUnit
  RemainderLocal WalkLocal ParamExp

/-- **Filters by equivalent predicates with any decidability instances.** -/
def filterBridge {α : Type*} (s : Finset α) (p q : α → Prop) (ip : DecidablePred p) (iq : DecidablePred q)
    (h : ∀ a, p a ↔ q a) : {r // r ∈ @Finset.filter α p ip s} ≃ {r // r ∈ @Finset.filter α q iq s} :=
  Equiv.subtypeEquivRight fun r =>
    ⟨fun hr => (@Finset.mem_filter α q iq s r).2 ⟨((@Finset.mem_filter α p ip s r).1 hr).1,
        (h r).1 ((@Finset.mem_filter α p ip s r).1 hr).2⟩,
      fun hr => (@Finset.mem_filter α p ip s r).2 ⟨((@Finset.mem_filter α q iq s r).1 hr).1,
        (h r).2 ((@Finset.mem_filter α q iq s r).1 hr).2⟩⟩

/-- **Nested filters** with any decidability instances. -/
def filterBridge₂ {α : Type*} (s : Finset α) (p q : α → Prop) (ip ip' : DecidablePred p) (iq iq' : DecidablePred q) :
    {r // r ∈ @Finset.filter α q iq (@Finset.filter α p ip s)} ≃
      {r // r ∈ @Finset.filter α q iq' (@Finset.filter α p ip' s)} :=
  Equiv.subtypeEquivRight fun r =>
    ⟨fun hr => by
      have h1 := (@Finset.mem_filter α q iq _ r).1 hr
      have h2 := (@Finset.mem_filter α p ip s r).1 h1.1
      exact (@Finset.mem_filter α q iq' _ r).2 ⟨(@Finset.mem_filter α p ip' s r).2 h2, h1.2⟩,
    fun hr => by
      have h1 := (@Finset.mem_filter α q iq' _ r).1 hr
      have h2 := (@Finset.mem_filter α p ip' s r).1 h1.1
      exact (@Finset.mem_filter α q iq _ r).2 ⟨(@Finset.mem_filter α p ip s r).2 h2, h1.2⟩⟩

lemma filterBridge_val {α : Type*} (s : Finset α) (p q : α → Prop) (ip : DecidablePred p) (iq : DecidablePred q)
    (h : ∀ a, p a ↔ q a) (r) : (filterBridge s p q ip iq h r).1 = r.1 := rfl

lemma filterBridge₂_val {α : Type*} (s : Finset α) (p q : α → Prop) (ip ip' : DecidablePred p)
    (iq iq' : DecidablePred q) (r) : (filterBridge₂ s p q ip ip' iq iq' r).1 = r.1 := rfl

namespace WGrid

variable {G : WGrid} {N : ℕ} [NeZero N] {GG : GaugeGroup N}

/-- **`𝐕_g` under a grid map** (see the module documentation). -/
theorem VgQ_transport (hG : GG.LieInput) {RW : ℕ}
    {IH I0 IT IH' I0' IT' : Type} (ωH : IH → RWalk G.hD RW)
    (KH : IH → Quad G.T N → (LBond G.T → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] Form1 N (SequenceAverages.N0 G.T))
    (ω0 : I0 → RWalk G.hD RW)
    (K0 : I0 → Quad G.T N → (LBond G.T → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] Form1 N (SequenceAverages.N0 G.T))
    (ωT : IT → RWalk G.hD RW)
    (KT : IT → Quad G.T N → (Form2 N (SequenceAverages.N0 G.T) × Form0 N (SequenceAverages.N0 G.T) ×
      Form1 N (SequenceAverages.N0 G.T)) →L[ℂ] Form1 N (SequenceAverages.N0 G.T))
    (ωH' : IH' → RWalk G.hD' RW)
    (KH' : IH' → Quad G.T' N → (LBond G.T' → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] Form1 N (SequenceAverages.N0 G.T'))
    (ω0' : I0' → RWalk G.hD' RW)
    (K0' : I0' → Quad G.T' N → (LBond G.T' → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] Form1 N (SequenceAverages.N0 G.T'))
    (ωT' : IT' → RWalk G.hD' RW)
    (KT' : IT' → Quad G.T' N → (Form2 N (SequenceAverages.N0 G.T') × Form0 N (SequenceAverages.N0 G.T') ×
      Form1 N (SequenceAverages.N0 G.T')) →L[ℂ] Form1 N (SequenceAverages.N0 G.T'))
    (a₃ a₅ : ℝ) (hmM : G.S'.mM = G.S.mM)
    (hmn : G.S.mM + G.n ≤ G.T.mT + G.T.k) (hmn' : G.S'.mM + G.n ≤ G.T'.mT + G.T'.k)
    (hvd : G.τ.isId = false → ∀ μ, ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) ∣ G.τ.v μ)
    (hdN : G.S.L ^ (G.S.mM + G.n) ∣ SequenceAverages.N0 G.T) (hdN' : G.S.L ^ (G.S.mM + G.n) ∣ SequenceAverages.N0 G.T')
    (hsm : 2 * (3 * G.S.L ^ (G.S.mM + G.n)) < SequenceAverages.N0 G.T)
    (hsm' : 2 * (3 * G.S.L ^ (G.S.mM + G.n)) < SequenceAverages.N0 G.T')
    (hO2 : ∀ x ∈ G.X, (G.S.ef x ∈ G.S.Ω (G.n + 2) ↔ G.S'.ef (G.τ.map x) ∈ G.S'.Ω (G.n + 2)))
    (Y : Finset (Tor (ellT G.T.L G.T.mT)))
    (hreg : ∀ c ∈ Y, ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ 3 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ)) →
      ofs (crd G.T 0 c) w ∈ G.X)
    (hYL : ∀ c ∈ Y, c ∈ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) G.S.mM G.n))
    (hY : ∀ c ∈ Y, c ∈ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) G.S.mM G.n) ∧ crd G.T 0 c ∈ G.X)
    (cset : Finset (Fin 4 × CoarseL (hS G.S) G.S.mT G.S.k G.n))
    (bset : Finset (Fin 4 × FineL (hS G.S) G.S.mT G.S.k G.n))
    (cset' : Finset (Fin 4 × CoarseL (hS G.S') G.S'.mT G.S'.k G.n))
    (bset' : Finset (Fin 4 × FineL (hS G.S') G.S'.mT G.S'.k G.n))
    (hbset : ∀ (μ : Fin 4) (z : Site (MultiscaleAverages.nn (hS G.T) G.T.mT G.T.k G.n)),
      upN (hS G.T) G.T.mT G.T.k G.n z ∈ G.X →
        (((μ, z) : Fin 4 × FineL (hS G.S) G.S.mT G.S.k G.n) ∈ bset ↔
          ((G.τ.σ μ, G.τn z) : Fin 4 × FineL (hS G.S') G.S'.mT G.S'.k G.n) ∈ bset'))
    (hcset : ∀ (μ : Fin 4) (y : Site (MultiscaleAverages.nn (hS G.T) G.T.mT G.T.k (G.n + 1)))
      (y' : Site (MultiscaleAverages.nn (hS G.T') G.T'.mT G.T'.k (G.n + 1))),
      upN (hS G.T) G.T.mT G.T.k G.n (MultiscaleAverages.up (hS G.T) G.T.mT G.T.k G.n y) ∈ G.X →
      MultiscaleAverages.up (hS G.T') G.T'.mT G.T'.k G.n y' = G.τn (MultiscaleAverages.up (hS G.T) G.T.mT G.T.k G.n y) →
        (((μ, y) : Fin 4 × CoarseL (hS G.S) G.S.mT G.S.k G.n) ∈ cset ↔
          ((G.τ.σ μ, y') : Fin 4 × CoarseL (hS G.S') G.S'.mT G.S'.k G.n) ∈ cset'))
    (hRn : 2 * ((7 * hS G.S + 2 : ℕ) : ℤ) < (MultiscaleAverages.nn (hS G.S) G.S.mT G.S.k G.n : ℤ))
    (hRn' : 2 * ((7 * hS G.S + 2 : ℕ) : ℤ) < (MultiscaleAverages.nn (hS G.S') G.S'.mT G.S'.k G.n : ℤ))
    (h1 : 1 ≤ hS G.T)
    (hDP : (((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * ((28 * hS G.S + 7 : ℕ) : ℤ) ≤ 2 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ))
    (rM g : ℝ) (Φ : Quad G.T N) (Φ' : Quad G.T' N)
    (hUτ : ∀ x ∈ G.X, ∀ μ, Φ'.U (G.τ.σ μ) (G.τ.map x) = Φ.U μ x)
    {O : Set (Form1 N (MultiscaleAverages.nn (hS G.S) G.S.mT G.S.k G.n))} (hO : O ∈ 𝓝 0) {A} (hA : A ∈ O)
    (hgO : G.GaugeGood Y cset bset rM g Φ.U O)
    (hstep : ∀ k (hk : StepCubes.stepCells (oldSeq G.S G.n) G.n k ⊆ Y), ∀ B ∈ O,
      cubeTQ (stepSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn'
          (stepFwd hmM hvd hdN hdN' Y hY k hk))
        (fun τ => ∀ c ∈ τ, c.val ∈ reachCells (S := G.T') G.S'.mM G.n
          (stepCellsW G.S' G.n G.mw G.hmw' G.hC'
            (stepFwd hmM hvd hdN hdN' Y hY k hk) :
              Set (Tor (ellT G.T'.L G.T'.mT))) (finT τ : Set _))
        (Finset.univ : Finset (stepSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn'
          (stepFwd hmM hvd hdN hdN' Y hY k hk))).toList
        (fun σ' A' => cubeFQ G.S' G.n G.mw G.hmw' G.hC' G.hD' ωH' KH' ω0' K0' ωT' KT' a₃ a₅ hG hmn'
          (stepFwd hmM hvd hdN hdN' Y hY k hk) σ'
          cset' bset' rM g Φ' A')
        (Y.image G.cellMap \ stepCellsW G.S' G.n G.mw G.hmw' G.hC'
          (stepFwd hmM hvd hdN hdN' Y hY k hk))
        (G.transportNL B) =
      cubeTQ (stepSigma0 G.S G.n G.mw G.hmw G.hC hmn k)
        (fun τ => ∀ c ∈ τ, c.val ∈ reachCells (S := G.T) G.S.mM G.n
          (stepCellsW G.S G.n G.mw G.hmw G.hC k : Set (Tor (ellT G.T.L G.T.mT))) (finT τ : Set _))
        (Finset.univ : Finset (stepSigma0 G.S G.n G.mw G.hmw G.hC hmn k)).toList
        (fun σ' A' => cubeFQ G.S G.n G.mw G.hmw G.hC G.hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn k σ' cset bset rM g Φ A')
        (Y \ stepCellsW G.S G.n G.mw G.hmw G.hC k) B)
    (htan : ∀ k (hk : StepCubes.stepCells (oldSeq G.S G.n) G.n k ⊆ Y), AnalyticAt ℂ (fun A' =>
      cubeTQ (stepSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn'
          (stepFwd hmM hvd hdN hdN' Y hY k hk))
        (fun τ => ∀ c ∈ τ, c.val ∈ reachCells (S := G.T') G.S'.mM G.n
          (stepCellsW G.S' G.n G.mw G.hmw' G.hC'
            (stepFwd hmM hvd hdN hdN' Y hY k hk) :
              Set (Tor (ellT G.T'.L G.T'.mT))) (finT τ : Set _))
        (Finset.univ : Finset (stepSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn'
          (stepFwd hmM hvd hdN hdN' Y hY k hk))).toList
        (fun σ' A'' => cubeFQ G.S' G.n G.mw G.hmw' G.hC' G.hD' ωH' KH' ω0' K0' ωT' KT' a₃ a₅ hG hmn'
          (stepFwd hmM hvd hdN hdN' Y hY k hk) σ'
          cset' bset' rM g Φ' A'')
        (Y.image G.cellMap \ stepCellsW G.S' G.n G.mw G.hmw' G.hC'
          (stepFwd hmM hvd hdN hdN' Y hY k hk)) A') 0)
    (hGan : ∀ y' : Site (MultiscaleAverages.nn (hS G.S') G.S'.mT G.S'.k (G.n + 1)),
      RetainedGauge.levelPoint G.S' (G.n + 1) y' ∈ G.S'.Γ (G.n + 1) →
        AnalyticAt ℂ (gaugeYW G.S' G.n cset' bset' rM (Vq (hS G.T') G.T'.mT G.T'.k Φ'.U G.n) g y') 0) :
    VgQ G.S' G.n G.mw G.hmw' G.hC' G.hD' ωH' KH' ω0' K0' ωT' KT' a₃ a₅ hG hmn' cset' bset' rM g (yUnion G.S' G.n) Φ'
        (Y.image G.cellMap) (G.transportNL A) =
      VgQ G.S G.n G.mw G.hmw G.hC G.hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g (yUnion G.S G.n) Φ Y A := by
  have hsm2 : 2 * (2 * G.S.L ^ (G.S.mM + G.n)) < SequenceAverages.N0 G.T := by omega
  have hsm2' : 2 * (2 * G.S.L ^ (G.S.mM + G.n)) < SequenceAverages.N0 G.T' := by omega
  have hm : G.n ≤ G.S.k := by have := G.hjk; omega
  have hmn'' : G.S.mM + G.n ≤ G.T'.mT + G.T'.k := by have := hmn'; rw [hmM] at this; exact this
  unfold VgQ
  refine RemainderLocal.Vg_transport G.transportNL (g : ℂ) Y (Y.image G.cellMap) hO hA
    ((filterBridge _ _ _ _ _ fun _ => Iff.rfl).trans ((stepCubesEquiv hmM hm hvd hdN hdN' hsm2 hsm2' Y hY).trans
      (filterBridge _ _ _ _ _ fun _ => Iff.rfl))) (fun k B hB => ?_) (fun k => ?_)
    ((filterBridge₂ _ _ _ _ _ _ _).trans ((ySitesEquiv hmM hmn hmn'' hvd hsm hsm' hO2 Y hreg hYL).trans
      (filterBridge₂ _ _ _ _ _ _ _))) (fun y B hB => ?_) (fun y => ?_)
  · obtain ⟨k, hk⟩ := k
    have hk' := (mem_filter_inst _ hk).2
    exact hstep k hk' B hB
  · obtain ⟨k, hk⟩ := k
    have hk' := (mem_filter_inst _ hk).2
    exact htan k hk'
  · obtain ⟨y, hy⟩ := y
    have h1' := mem_filter_inst _ hy
    have h2 := mem_filter_inst _ h1'.1
    exact gaugeY_term_transport hmM hmn hmn'' hvd hsm hsm' hO2 Y hreg hYL cset bset cset' bset' hbset hcset hRn hRn'
      h1 hDP rM g Φ Φ' hUτ ⟨y, Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, h2.2⟩, h1'.2⟩⟩ B
      (hgO.imp_right fun h => h y h2.2 h1'.2 B hB)
  · exact hGan _ (mem_filter_inst _ ((mem_filter_inst _ (((filterBridge₂ _ _ _ _ _ _ _).trans
      ((ySitesEquiv hmM hmn hmn'' hvd hsm hsm' hO2 Y hreg hYL).trans (filterBridge₂ _ _ _ _ _ _ _))) y).2).1)).2

end WGrid

end GridMaps
end CoreLean
