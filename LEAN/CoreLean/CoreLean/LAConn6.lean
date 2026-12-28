module

public import CoreLean.LAConsGoodBg
public import CoreLean.LAConn4
public import CoreLean.LAConn3
public import CoreLean.LAConn5
public import CoreLean.LAV5

@[expose] public section

/-! # The potentials vanish at the unions which are not domains

`prop:localised-action`(i) sums over the domains `Y ∈ 𝐃_n`: every term of the potential `𝐕(Y)` lives on a connected
union, so `𝐕(Y) = 0` at a union `Y` of cubes of `π_n` which is not wall-connected.

* The cube terms of `𝐕_g(Y)`: the term of the cube `□` at `Y` is the term of the parameters `σ = Y \ Y_c(□)`, which
  vanishes unless every cube of `σ` is joined to `Y_c(□)` inside `Y` (`liftT_reach_wconn`); `Y_c(□)` consists of `4⁴`
  cubes (`stepCells_wconn`), so then `Y` is wall-connected.
* The gauge-fixing and the Jacobian terms have the unions `ballCells` of `2⁴` cubes (`ballCells_wconn`).
* The constituents: the centres are wall-connected (`consCc_wconn`, from `LAConn3`); a term of the first two kinds at
  `Y` is the term of `σ = Y \ Y_𝔠` and vanishes unless `Y` is wall-connected as above; a term of the third kind at `Y`
  comes from a union `Y₀ ⊃ Y_𝔠` with `Y₀^{∼2} = Y`, which is wall-connected if the term does not vanish, and then so is
  `Y` (`enl2Cells_wconn`). -/

open Set
open scoped Classical

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages WalkFamilies RemainderLocal RetainedSmallField
  RetainedGauge RetainedVariational LatticePaths RelativeAverage AxialReference WalkLocal BlockFormDirichlet PairConcrete
  BlockPaths AverageHolo ParamExp WalkBridge

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

section Inst

variable (S : SeqDom) (n mw : ℕ) (hmw' : mw ≤ (oldSeq S n).mM) (hC : WalkLocal.RetainedBaseCells (oldSeq S n) mw)

local notation "TT" => WalkFamilies.walkSeq S n mw hmw' hC

omit [NeZero N] in
/-- **The centres of the constituents are wall-connected.** -/
theorem consCc_wconn (hmn : S.mM + n ≤ (TT).mT + (TT).k) (hM2 : 2 ≤ S.L ^ S.mM) (hL2 : 2 ≤ S.L) (hnk : n ≤ S.k)
    (OD : OldTermData S n) (i : ConsIdx S n) (hi : ∀ τ g, i = Sum.inl (τ, g) → τ.Mem OD) :
    WConn (piSide (S := TT) S.mM n)
      ((consCc S n mw hmw' hC hmn i : Finset _) : Set (Tor (ellT (TT).L (TT).mT))) := by
  rcases i with ⟨τ, g⟩ | ⟨m, k⟩
  · rcases τ with ⟨j, X, z⟩ | ⟨j, z⟩
    · obtain ⟨-, hjn, -, hX, -⟩ := hi _ g rfl
      exact hat_domain_wconn S n mw hmw' hC hmn hL2 hjn hX
    · exact hat_actCube_wconn S n mw hmw' hC hmn hM2 j z
  · exact hat_cube0_wconn S n mw hmw' hC hmn hM2 (by have := m.2; omega) k.1

omit [NeZero N] in
/-- The indices of `K₁₂` are those of the old terms. -/
lemma mem_consK12_mem (hnk : n ≤ S.k) (OD : OldTermData S n) {i : ConsIdx S n}
    (hi : i ∈ consK12 OD (oldTerms_finite (S := S) hnk OD).toFinset) :
    ∀ τ g, i = Sum.inl (τ, g) → τ.Mem OD := by
  intro τ g hτ
  obtain ⟨⟨τ', g'⟩, hmem, he⟩ := Finset.mem_map.1 hi
  rw [hτ] at he
  simp only [Function.Embedding.inl_apply, Sum.inl.injEq, Prod.mk.injEq] at he
  obtain ⟨rfl, -⟩ := he
  exact (oldTerms_finite (S := S) hnk OD).mem_toFinset.1 (Finset.mem_filter.1 (Finset.mem_product.1 hmem).1).1

omit [NeZero N] in
/-- **The cube terms vanish off the wall-connected unions.** -/
theorem cubeT_eq_zero_of_not_wconn (hmn : S.mM + n ≤ (TT).mT + (TT).k) {W : Type*}
    (k : Fin 4 → Fin (StepCubes.stepQ (oldSeq S n) n)) (l : List (stepSigma0 S n mw hmw' hC hmn k))
    (F : W → (stepSigma0 S n mw hmw' hC hmn k → ℂ) → ℂ) {Y : Finset (Tor (ellT (TT).L (TT).mT))}
    (hk : stepCellsW S n mw hmw' hC k ⊆ Y)
    (hY : ¬ WConn (piSide (S := TT) S.mM n) (Y : Set (Tor (ellT (TT).L (TT).mT)))) :
    cubeT (stepSigma0 S n mw hmw' hC hmn k)
      (fun τ => ∀ c ∈ τ, c.val ∈ reachCells (S := TT) S.mM n
        (stepCellsW S n mw hmw' hC k : Set (Tor (ellT (TT).L (TT).mT))) (finT τ : Set (Tor (ellT (TT).L (TT).mT))))
      l F (Y \ stepCellsW S n mw hmw' hC k) = 0 := by
  funext A
  by_contra hne
  have hC' : WConn (piSide (S := TT) S.mM n)
      ((stepCellsW S n mw hmw' hC k : Finset _) : Set (Tor (ellT (TT).L (TT).mT))) := by
    rw [piSide_walk S n mw hmw' hC]
    exact StepCubes.stepCells_wconn (oldSeq S n) n k
  have h := liftT_reach_wconn S n mw hmw' hC hmn _ _ _ _ hne hC'
  rw [Finset.union_sdiff_of_subset hk] at h
  exact hY h

/-- **`𝐕_g(Y)` vanishes at a union which is not wall-connected**, when the unions of the points are. -/
theorem Vg_eq_zero_of_not_wconn {ι F : Type*} [Fintype ι] [NormedAddCommGroup F] [NormedSpace ℂ F] {π : Type*}
    (hmn : S.mM + n ≤ (TT).mT + (TT).k) (g : ℂ)
    (Fk : ∀ k : Fin 4 → Fin (StepCubes.stepQ (oldSeq S n) n), (ι → F) → (stepSigma0 S n mw hmw' hC hmn k → ℂ) → ℂ)
    (Py : Finset π) (Yy : π → Finset (Tor (ellT (TT).L (TT).mT))) (Gy : π → (ι → F) → ℂ)
    (hYy : ∀ y ∈ Py, WConn (piSide (S := TT) S.mM n) (Yy y : Set (Tor (ellT (TT).L (TT).mT))))
    {Y : Finset (Tor (ellT (TT).L (TT).mT))}
    (hY : ¬ WConn (piSide (S := TT) S.mM n) (Y : Set (Tor (ellT (TT).L (TT).mT)))) (A : ι → F) :
    Vg g Finset.univ (fun k => stepCellsW S n mw hmw' hC k)
      (fun k => cubeT (stepSigma0 S n mw hmw' hC hmn k)
        (fun τ => ∀ c ∈ τ, c.val ∈ reachCells (S := TT) S.mM n
          (stepCellsW S n mw hmw' hC k : Set (Tor (ellT (TT).L (TT).mT))) (finT τ : Set (Tor (ellT (TT).L (TT).mT))))
        (Finset.univ : Finset (stepSigma0 S n mw hmw' hC hmn k)).toList (Fk k))
      Py Yy Gy Y A = 0 := by
  refine Vg_eq_zero_of _ _ _ _ _ _ _ Y A (fun k _ hk => ?_) fun y hy hyY => hY (hyY ▸ hYy y hy)
  rw [cubeT_eq_zero_of_not_wconn S n mw hmw' hC hmn k _ (Fk k) hk hY]
  exact ⟨Filter.EventuallyEq.rfl, rfl⟩

/-- **`𝐕_J(Y)` vanishes at a union which is not wall-connected**, when the unions of the terms are. -/
theorem VJ_eq_zero_of_not_wconn {ρ ι F : Type*} (R : Finset ρ) (Yr : ρ → Finset (Tor (ellT (TT).L (TT).mT)))
    (Jr : ρ → (ι → F) → ℂ) (hYr : ∀ r ∈ R, WConn (piSide (S := TT) S.mM n) (Yr r : Set (Tor (ellT (TT).L (TT).mT))))
    {Y : Finset (Tor (ellT (TT).L (TT).mT))}
    (hY : ¬ WConn (piSide (S := TT) S.mM n) (Y : Set (Tor (ellT (TT).L (TT).mT)))) (A : ι → F) :
    VJ R Yr Jr Y A = 0 := by
  unfold VJ
  refine Finset.sum_eq_zero fun r hr => ?_
  simp only [Finset.mem_filter] at hr
  exact absurd (hr.2 ▸ hYr r hr.1) hY

omit [NeZero N] in
/-- **The unions `yUnion` are wall-connected.** -/
theorem yUnion_wconn (y : Site (nn (hS S) S.mT S.k (n + 1))) :
    WConn (piSide (S := TT) S.mM n)
      (↑(show Finset (Tor (ellT (TT).L (TT).mT)) from yUnion S n y) : Set (Tor (ellT (TT).L (TT).mT))) :=
  StepCubes.ballCells_wconn (p := ellT S.L S.mT) (((S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k n) _

omit [NeZero N] in
/-- **The unions `rUnion` are wall-connected.** -/
theorem rUnion_wconn (q : (Fin 4 × CoarseL (hS S) S.mT S.k n) ⊕ (Fin 4 × FineL (hS S) S.mT S.k n)) :
    WConn (piSide (S := TT) S.mM n)
      (↑(show Finset (Tor (ellT (TT).L (TT).mT)) from rUnion S n q) : Set (Tor (ellT (TT).L (TT).mT))) := by
  rcases q with c | b
  · exact StepCubes.ballCells_wconn (p := ellT S.L S.mT) (((S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k n) _
  · exact StepCubes.ballCells_wconn (p := ellT S.L S.mT) (((S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k n) _

/-- **The constituent part `𝐕_cons(Y)` vanishes at a union which is not wall-connected**, when the centres are. -/
theorem VconsQ_eq_zero_of_not_wconn {hM : 12 ≤ (TT).L ^ (TT).mM} {hR : 12 * (TT).L ≤ (TT).R}
    {ΩD : Set (Tor (ellT (TT).L (TT).mT))} (hD : GridDirichlet (TT) hM hR ΩD) [Fact (S.IsWide ΩD)] {RW : ℕ}
    {IH I0 IT : Type} (ωH : IH → RWalk hD RW)
    (KH : IH → Quad (TT) N → (LBond (TT) → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] Form1 N (SequenceAverages.N0 (TT)))
    (ω0 : I0 → RWalk hD RW)
    (K0 : I0 → Quad (TT) N → (LBond (TT) → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] Form1 N (SequenceAverages.N0 (TT)))
    (ωT : IT → RWalk hD RW)
    (KT : IT → Quad (TT) N → (Form2 N (SequenceAverages.N0 (TT)) × Form0 N (SequenceAverages.N0 (TT)) ×
      Form1 N (SequenceAverages.N0 (TT))) →L[ℂ] Form1 N (SequenceAverages.N0 (TT)))
    (a₃ a₅ : ℝ) (hG : G.LieInput) (hmn : S.mM + n ≤ (TT).mT + (TT).k)
    (cset : Finset (Fin 4 × CoarseL (hS S) S.mT S.k n)) (bset : Finset (Fin 4 × FineL (hS S) S.mT S.k n))
    (rM g : ℝ) (Φ : Quad (TT) N) {ι : Type*} (K₁₂ K₃ : Finset ι) (Cc : ι → Finset (Tor (ellT (TT).L (TT).mT)))
    (Kf : ι → Form1 N (SequenceAverages.N0 (TT)) → ℂ)
    (hCc : ∀ i ∈ K₁₂ ∪ K₃, WConn (piSide (S := TT) S.mM n) (Cc i : Set (Tor (ellT (TT).L (TT).mT))))
    {Y : Finset (Tor (ellT (TT).L (TT).mT))}
    (hY : ¬ WConn (piSide (S := TT) S.mM n) (Y : Set (Tor (ellT (TT).L (TT).mT))))
    (A : Form1 N (nn (hS S) S.mT S.k n)) :
    VconsQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g Φ K₁₂ K₃ Cc Kf Y A = 0 := by
  have hterm : ∀ i ∈ K₁₂ ∪ K₃, ∀ Y' : Finset (Tor (ellT (TT).L (TT).mT)), Cc i ⊆ Y' →
      consTQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn (Cc i) cset bset rM g Φ (Kf i) (Y' \ Cc i) A ≠ 0 →
      WConn (piSide (S := TT) S.mM n) (Y' : Set (Tor (ellT (TT).L (TT).mT))) := fun i hi Y' hsub hne => by
    unfold consTQ cubeTQ at hne
    have h := liftT_reach_wconn S n mw hmw' hC hmn _ _ _ _ hne (hCc i hi)
    rwa [Finset.union_sdiff_of_subset hsub] at h
  unfold VconsQ Vcons
  rw [Finset.sum_eq_zero, Finset.sum_eq_zero, add_zero]
  · intro Y₀ hY₀
    rw [Finset.mem_filter, Finset.mem_powerset] at hY₀
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [Finset.mem_filter] at hi
    by_contra hne
    have h := hterm i (Finset.mem_union_right _ hi.1) Y₀ hi.2 hne
    refine hY ?_
    rw [← hY₀.2]
    exact enl2Cells_wconn S n mw hmw' hC hmn
      (fun c hc => (lat_piSide_finite (S := TT) hmn).mem_toFinset.1 (hY₀.1 hc)) h
  · intro i hi
    rw [Finset.mem_filter] at hi
    by_contra hne
    exact hY (hterm i (Finset.mem_union_left _ hi.1) Y hi.2 hne)

end Inst

end RetainedUnit
end CoreLean
