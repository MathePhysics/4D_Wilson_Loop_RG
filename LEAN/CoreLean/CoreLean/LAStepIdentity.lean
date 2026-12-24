module

public import CoreLean.RemRowsLocal
public import CoreLean.RemDMap
public import CoreLean.LAVIh
public import CoreLean.LAConn6
public import CoreLean.LAStepSum

@[expose] public section

/-! # The potentials of the background as a sum over the domains which meet `Λ`

`prop:localised-action`(i): `lem:remainder-local`(i) and the division of the old terms give the sum of
`𝐕_g(Y) + 𝐕_J(Y) + 𝐕_c(Y)` over all unions `Y` of cubes of `π_n`. The three functions vanish at the unions which are not
wall-connected (`LAConn6`), and at the unions `Y` such that the field `A` vanishes at the bonds with the point in `Y`
(`lem:remainder-local`(ii) and `VconsQ_eq_zero_far`). If `A` vanishes at the bonds with the point in every union which
does not meet `Λ`, the sum runs over the `Y ∈ 𝐃_n` which meet `Λ`.
* `rowsQ_zero` : the rows vanish at `A = 0`.
* `background_sum` : the sum over the domains. -/

open Set
open scoped Classical Matrix.Norms.L2Operator
open Filter Topology Metric

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage AxialReference WalkLocal BlockFormDirichlet PairConcrete RemainderLocal BlockPaths
  WalkFamilies WalkBridge RetainedSmallField

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

variable (S : SeqDom) (n mw : ℕ) (hmw' : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)

local notation "TT" => WalkFamilies.walkSeq S n mw hmw' hC
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The rows of the constraint field vanish at `A = 0`.** -/
theorem rowsQ_zero (hG : G.LieInput) {rM : ℝ} (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n)
    (hh : 1 ≤ hS S) (hmT : 1 ≤ S.mT) (hj : n < S.k) (hrM : 0 < rM) (g : ℝ) (Φ : Quad (TT) N)
    (hV : σ.Vref = Vq (hS S) S.mT S.k Φ.U n) :
    rowsQ S n mw hmw' hC hG σ.cset σ.bset rM g Φ 0 = 0 := by
  have h0 : BprimeW σ.cset σ.bset rM (Vq (hS S) S.mT S.k Φ.U n) ((g : ℂ) • (0 : Form1 N (nn (hS S) S.mT S.k n))) = 0 := by
    rw [← hV, smul_zero]
    have h := (hD_order_two (σ := σ) hh hmT hj hrM).1
    have hC0 : σ.Cmap (0 : Form1 N (nn (hS S) S.mT S.k n)) = 0 := by
      exact map_zero (CmapL σ)
    show σ.Cmap 0 - σ.hmap (Dset σ (a7 (hS S) rM) (σ.Cmap 0)) = 0
    rw [hC0, h, sub_zero]
  unfold rowsQ
  rw [h0, map_zero, map_zero]
  rfl

omit [NeZero N] in
/-- The sum of three functions of the unions of cubes of `π_n` which vanish at the unions which are not wall-connected
and at those which do not meet `Λ`. -/
theorem sum_three_eq_domains (hmn : S.mM + n ≤ S.mT + S.k) (f₁ f₂ f₃ : Finset (Tor (ellT S.L S.mT)) → ℂ)
    (Λ : Set (Tor (ellT S.L S.mT)))
    (hW : ∀ Y : Finset (Tor (ellT S.L S.mT)), ¬ WConn (piSide (S := S) S.mM n) (Y : Set (Tor (ellT S.L S.mT))) →
      f₁ Y = 0 ∧ f₂ Y = 0 ∧ f₃ Y = 0)
    (hΛ : ∀ Y ∈ (lat_piSide_finite (S := S) hmn).toFinset.powerset,
      (⋃ c ∈ (Y : Set (Tor (ellT S.L S.mT))), cell (piSide (S := S) S.mM n) c) ∩ Λ = ∅ →
      f₁ Y = 0 ∧ f₂ Y = 0 ∧ f₃ Y = 0) :
    ∑ Y ∈ (lat_piSide_finite (S := S) hmn).toFinset.powerset, (f₁ Y + f₂ Y) +
        ∑ Y ∈ (lat_piSide_finite (S := S) hmn).toFinset.powerset, f₃ Y =
      ∑ᶠ (Y : Set (Tor (ellT S.L S.mT))) (_ : IsLocDomain S n Y ∧ (Y ∩ Λ).Nonempty),
        (f₁ (cellsOf S n hmn Y) + (f₂ (cellsOf S n hmn Y) + f₃ (cellsOf S n hmn Y))) := by
  have h0 : ∀ Y, f₁ Y = 0 ∧ f₂ Y = 0 ∧ f₃ Y = 0 → f₁ Y + (f₂ Y + f₃ Y) = 0 := fun Y h => by
    rw [h.1, h.2.1, h.2.2, add_zero, add_zero]
  rw [← Finset.sum_add_distrib]
  exact (Finset.sum_congr rfl fun Y _ => add_assoc _ _ _).trans
    (sum_powerset_eq_domains (S := S) (n := n) hmn (fun Y => f₁ Y + (f₂ Y + f₃ Y)) Λ
      (fun Y _ h => h0 Y (hW Y h)) (fun Y hY h => h0 Y (hΛ Y hY h)))

omit [NeZero N] in
/-- The cube terms `cubeTQ`, whose function depends on the lift, vanish off the wall-connected unions
(`cubeT_eq_zero_of_not_wconn`). -/
theorem cubeTQ_eq_zero_of_not_wconn (hmn : S.mM + n ≤ (TT).mT + (TT).k) {W : Type*}
    (k : Fin 4 → Fin (StepCubes.stepQ (oldSeq S n) n)) (l : List (stepSigma0 S n mw hmw' hC hmn k))
    (F : Finset (stepSigma0 S n mw hmw' hC hmn k) → W → (stepSigma0 S n mw hmw' hC hmn k → ℂ) → ℂ)
    {Y : Finset (Tor (ellT (TT).L (TT).mT))} (hk : stepCellsW S n mw hmw' hC k ⊆ Y)
    (hY : ¬ WConn (piSide (S := TT) S.mM n) (Y : Set (Tor (ellT (TT).L (TT).mT)))) (A : W) :
    cubeTQ (stepSigma0 S n mw hmw' hC hmn k)
      (fun τ => ∀ c ∈ τ, c.val ∈ reachCells (S := TT) S.mM n
        (stepCellsW S n mw hmw' hC k : Set (Tor (ellT (TT).L (TT).mT))) (finT τ : Set (Tor (ellT (TT).L (TT).mT))))
      l F (Y \ stepCellsW S n mw hmw' hC k) A = 0 := by
  by_contra hne
  have hC' : WConn (piSide (S := TT) S.mM n)
      ((stepCellsW S n mw hmw' hC k : Finset _) : Set (Tor (ellT (TT).L (TT).mT))) := by
    rw [piSide_walk S n mw hmw' hC]
    exact StepCubes.stepCells_wconn (oldSeq S n) n k
  unfold cubeTQ at hne
  have h := liftT_reach_wconn S n mw hmw' hC hmn _ _ _ _ hne hC'
  rw [Finset.union_sdiff_of_subset hk] at h
  exact hY h

/-- **`𝐕_g(Y)` and `𝐕_J(Y)` vanish at a union which is not wall-connected.** -/
theorem VgQ_VJQ_eq_zero_of_not_wconn {hM : 12 ≤ (TT).L ^ (TT).mM} {hR : 12 * (TT).L ≤ (TT).R}
    (hD : GridDirichlet (TT) hM hR (Set.univ : Set (Tor (ellT (TT).L (TT).mT)))) {RW : ℕ}
    {IH I0 IT : Type} (ωH : IH → RWalk hD RW)
    (KH : IH → Quad (TT) N → (LBond (TT) → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 (TT)))
    (ω0 : I0 → RWalk hD RW)
    (K0 : I0 → Quad (TT) N → (LBond (TT) → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 (TT)))
    (ωT : IT → RWalk hD RW)
    (KT : IT → Quad (TT) N → (Form2 N (SequenceAverages.N0 (TT)) × Form0 N (SequenceAverages.N0 (TT)) ×
      Form1 N (SequenceAverages.N0 (TT))) →L[ℂ] Form1 N (SequenceAverages.N0 (TT)))
    (a₃ a₅ : ℝ) (hG : G.LieInput) (hmn : S.mM + n ≤ (TT).mT + (TT).k)
    (cset : Finset (Fin 4 × CoarseL (hS S) S.mT S.k n)) (bset : Finset (Fin 4 × FineL (hS S) S.mT S.k n))
    (rM g : ℝ) (Φ : Quad (TT) N) {Y : Finset (Tor (ellT (TT).L (TT).mT))}
    (hY : ¬ WConn (piSide (S := TT) S.mM n) (Y : Set (Tor (ellT (TT).L (TT).mT))))
    (A : Form1 N (nn (hS S) S.mT S.k n)) :
    VgQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g (yUnion S n) Φ Y A = 0 ∧
      VJQ S n mw hmw' hC hG cset bset rM g (rUnion S n) Φ Y A = 0 := by
  constructor
  · unfold VgQ
    refine Vg_eq_zero_of _ _ _ _ _ _ _ Y A (fun k _ hk => ?_)
      fun y _ hyY => hY (hyY ▸ yUnion_wconn S n mw hmw' hC y)
    have hz := cubeTQ_eq_zero_of_not_wconn S n mw hmw' hC hmn k
      (Finset.univ : Finset (stepSigma0 S n mw hmw' hC hmn k)).toList
      (fun σ' A => cubeFQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn k σ' cset bset rM g Φ A) hk hY
    exact ⟨Filter.Eventually.of_forall hz, hz A⟩
  · unfold VJQ
    exact VJ_eq_zero_of_not_wconn S n mw hmw' hC _ _ _ (fun q _ => rUnion_wconn S n mw hmw' hC q) hY A

/-- **The sum of the potentials of the background over the domains `Y ∈ 𝐃_n` which meet `Λ`** (see the module
documentation). -/
theorem background_sum (hn : n < S.k) (hlev : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l)
    {hM : 12 ≤ (TT).L ^ (TT).mM} {hR : 12 * (TT).L ≤ (TT).R}
    (hD : GridDirichlet (TT) hM hR (Set.univ : Set (Tor (ellT (TT).L (TT).mT)))) (h3L : 3 * S.L ≤ S.L ^ mw)
    (hR8 : 8 ≤ S.R) (hM2 : 2 ≤ S.L ^ S.mM) (hL2 : 2 ≤ S.L) {RW : ℕ}
    {IH I0 IT : Type} {ωH : IH → RWalk hD RW}
    {KH : IH → Quad (TT) N → (LBond (TT) → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 (TT))}
    {ω0 : I0 → RWalk hD RW}
    {K0 : I0 → Quad (TT) N → (LBond (TT) → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 (TT))}
    {ωT : IT → RWalk hD RW}
    {KT : IT → Quad (TT) N → (Form2 N (SequenceAverages.N0 (TT)) × Form0 N (SequenceAverages.N0 (TT)) ×
      Form1 N (SequenceAverages.N0 (TT))) →L[ℂ] Form1 N (SequenceAverages.N0 (TT))}
    {a₃ a₅ κ₁ β B δ θ ccube cE γ : ℝ} {RX : ℕ} {c₁₂ C₁₉ : ℝ} (hG : G.LieInput)
    (hPF : ∀ Yc, PFConclusions hG S.mM n Yc κ₁ β B δ θ ccube cE γ RX ωH KH ω0 K0 ωT KT c₁₂ C₁₉ a₃ a₅)
    (hmn : S.mM + n ≤ (TT).mT + (TT).k) (hκ : 0 < κ₁) {κp rM : ℝ} (hrM : 0 < rM)
    (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n) (hh : 1 ≤ hS S) (hmT : 1 ≤ S.mT) (g : ℝ)
    (U : Config N (SequenceAverages.N0 (TT)))
    (v : Form1 N (SequenceAverages.N0 (TT)) × Form2 N (SequenceAverages.N0 (TT)) × Form0 N (SequenceAverages.N0 (TT)) ×
      Form1 N (SequenceAverages.N0 (TT)))
    (hV : σ.Vref = Vq (hS S) S.mT S.k (Quad.move U v).U n) (hcO : ∀ c ∈ σ.cset, c ∈ cO S n)
    (hv : LieCQuad G v) (hskew : ∀ μ ν x, v.2.1 μ ν x = -v.2.1 ν μ x)
    (hadm : WalkFamilies.Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) Set.univ
      (Quad.move U v))
    (OD : OldTermData S n) (Kf : ConsIdx S n → Form1 N (SequenceAverages.N0 (TT)) → ℂ) (hK0 : ∀ i, Kf i 0 = 0)
    (A : Form1 N (nn (hS S) S.mT S.k n))
    (h𝔟s : ∀ Z : Set (Tor (ellT (TT).L (TT).mT)), Real.exp (112 * κ₁) * retainedTripleSetLayerNorm Z (fun _ => 1)
      (rowsOf Z (rowsQ S n mw hmw' hC hG σ.cset σ.bset rM g (Quad.move U v) A)) ≤ c₁₂)
    (hgood : ∀ i ∈ consK12 OD (oldTerms_finite (S := S) (Nat.le_of_lt hn) OD).toFinset ∪ consK3 S n,
      ConsGood S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn σ.cset σ.bset rM g (Quad.move U v) A
        κ₁ κp (consCc S n mw hmw' hC hmn i) (Kf i))
    -- `𝐕_g` and `𝐕_J` vanish at the unions on which `A` vanishes
    (hgJ : ∀ Y : Finset (Tor (ellT (TT).L (TT).mT)),
      (∀ μ z, levelPoint S n z ∈ (⋃ c ∈ (Y : Set (Tor (ellT (TT).L (TT).mT))), cell (piSide (S := TT) S.mM n) c) →
        A μ z = 0) →
      VgQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn σ.cset σ.bset rM g (yUnion S n) (Quad.move U v) Y A = 0 ∧
      VJQ S n mw hmw' hC hG σ.cset σ.bset rM g (rUnion S n) (Quad.move U v) Y A = 0)
    (Λ : Set (Tor (ellT S.L S.mT)))
    (hΛ : ∀ Y, IsCubeUnion S (gridSide S (S.L ^ S.mM) n) Y → Y ∩ Λ = ∅ → ∀ μ z, levelPoint S n z ∈ Y → A μ z = 0) :
    ∑ Y ∈ (lat_piSide_finite (S := TT) hmn).toFinset.powerset,
        (VgQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn σ.cset σ.bset rM g (yUnion S n) (Quad.move U v) Y A +
          VJQ S n mw hmw' hC hG σ.cset σ.bset rM g (rUnion S n) (Quad.move U v) Y A) +
      ∑ Y ∈ (lat_piSide_finite (S := TT) hmn).toFinset.powerset,
        VconsQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn σ.cset σ.bset rM g (Quad.move U v)
          (consK12 OD (oldTerms_finite (S := S) (Nat.le_of_lt hn) OD).toFinset) (consK3 S n)
          (consCc S n mw hmw' hC hmn) Kf Y A =
      ∑ᶠ (Y : Set (Tor (ellT S.L S.mT))) (_ : IsLocDomain S n Y ∧ (Y ∩ Λ).Nonempty),
        (VgQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn σ.cset σ.bset rM g (yUnion S n) (Quad.move U v)
            (cellsOf S n hmn Y) A +
          (VJQ S n mw hmw' hC hG σ.cset σ.bset rM g (rUnion S n) (Quad.move U v) (cellsOf S n hmn Y) A +
          VconsQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn σ.cset σ.bset rM g (Quad.move U v)
            (consK12 OD (oldTerms_finite (S := S) (Nat.le_of_lt hn) OD).toFinset) (consK3 S n)
            (consCc S n mw hmw' hC hmn) Kf (cellsOf S n hmn Y) A)) := by
  refine sum_three_eq_domains S n hmn _ _ _ Λ (fun Y hY => ?_) (fun Y hYP hY => ?_)
  · -- the unions which are not wall-connected
    obtain ⟨h1, h2⟩ := VgQ_VJQ_eq_zero_of_not_wconn S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn σ.cset σ.bset rM g
      (Quad.move U v) hY A
    exact ⟨h1, h2, VconsQ_eq_zero_of_not_wconn S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn σ.cset σ.bset rM g
      (Quad.move U v) (consK12 OD (oldTerms_finite (S := S) (Nat.le_of_lt hn) OD).toFinset) (consK3 S n)
      (consCc S n mw hmw' hC hmn) Kf (fun i hi => consCc_wconn S n mw hmw' hC hmn hM2 hL2 hn.le OD i fun τ e hie => by
        rcases Finset.mem_union.1 hi with h | h
        · exact mem_consK12_mem S n hn.le OD h τ e hie
        · subst hie
          exact absurd h (by simp [consK3])) hY A⟩
  · -- the unions which do not meet `Λ`
    have hYc : IsCubeUnion S (gridSide S (S.L ^ S.mM) n)
        (⋃ c ∈ (Y : Set (Tor (ellT S.L S.mT))), cell (piSide (S := S) S.mM n) c) :=
      ⟨Y, fun c hc => by
        rw [GridMaps.gridSide_eq_piSide]
        exact (lat_piSide_finite (S := S) hmn).mem_toFinset.1 (Finset.mem_powerset.1 hYP hc),
        by rw [GridMaps.gridSide_eq_piSide]; rfl⟩
    have hA0 := hΛ _ hYc hY
    obtain ⟨h1, h2⟩ := hgJ Y hA0
    refine ⟨h1, h2, ?_⟩
    have hz := rowsQ_zero S n mw hmw' hC hG σ hh hmT hn hrM g (Quad.move U v) hV
    exact VconsQ_eq_zero_far S n mw hmw' hC hD hG hPF hmn hκ σ.cset σ.bset rM g U v hv hskew hadm A
      (fun Yc τ => h𝔟s _) (consK12 OD (oldTerms_finite (S := S) (Nat.le_of_lt hn) OD).toFinset) (consK3 S n)
      (consCc S n mw hmw' hC hmn) Kf hgood (fun i _ => hK0 i) Y (fun Yc τ hsub c _ => by
        have h := rowsQ_local S n mw hmw' hC hn hlev hD h3L hR8 hG σ.cset σ.bset hcO rM g (m := S.mM)
          (Yc := Yc) (σ := τ) (Quad.move U v).U (Quad.move U v).U (fun _ _ _ _ => rfl) A 0
          (fun μ z hz _ => hA0 μ z (hsub hz)) (Quad.move U v) (Quad.move U v) rfl rfl
        rw [h, hz]
        rfl)

end RetainedUnit
end CoreLean
