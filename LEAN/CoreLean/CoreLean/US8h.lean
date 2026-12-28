module

public import CoreLean.MW2f3b
public import CoreLean.US8f
public import CoreLean.US8g

@[expose] public section

/-! # `lem:unit-second-entry`, US8h: the family of the terms of the current

BALABAN_CORE.tex, proof of `lem:unit-second-entry`, "The term of the current": "For each `κ` let `𝒥_κ` be the operator
... with ... `𝒯^{(1)}_κ𝔰_𝐉` ... and with the walk `ω̂(κ)` of the remark before `lem:minimiser-walks`. ... the operators
`𝒥_κ` form a family of walk terms from data to data with the exponent `0`, a constant `Cγ`, and a quarter of the rate of
`(𝒯^{(1)}_κ)`; at a quadruple as in (i) their sum is the operator of the second term of `eq:unit-form`, because
`Σ_κ𝒯^{(1)}_κ𝔰_𝐉 = H₁^T𝐉`. They are defined, holomorphic, and covariant as the terms `Δ^{(2)}_κ` there".

The term `𝒥_κ(Φ) = 𝒥_{𝒯_κ(Φ)𝔰}` at `V = Mⁿ(𝐔)` (`jTerm`), the second entry restricted to the region where `𝒯_κ` reads it
(`secondRest`, as for `Δ^{(2)}_κ`, `deltaTerm`); at an admissible quadruple it is the core's term (`jTerm_eq_core`).
From a family `(𝒯_κ)` (sources in divergence form to data, exponent `0`, rate `δ_T`) whose outputs vanish off `□̃_0⁰`
at every quadruple, with the bound of its outputs near `□₀` (`data_term_le`, the second entry of size `γ`), and the bounds
and the analyticity of the unit maps at the bonds of `𝖼(𝒪)` whose boxes lie in `□̃_0⁴`: (W1) by `jop_blk_le`,
`jop_blk_zero`, `jop_congr_data`; (W2) by `jop_congr_V` (the configuration on the boxes, `Vq_local_blocks`), by
`jop_analyticAt`, and by `jop_gauge` with `Vq_gauge_level` and the covariance of `(𝒯_κ)`; (W3) from that of `(𝒯_κ)`
(`jTerm_family`); and `Σ_κ𝒥_κ = 𝒥_{T𝔰}` where `(𝒯_κ)` expands `T` (`jTerm_expansion`).
* `jTerm`, `jTerm_eq_core`, `jTerm_family`, `jTerm_expansion`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal SFBounds BlockFormDirichlet WalkBridge PartitionUnity
  SequenceOperators CompressedInverse RetainedUnit ConcretePairing MultiscaleAverages RetainedGauge

open scoped Classical

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

variable {S : SeqDom} {n : ℕ}

local notation "Fm" => Form1 N (nn (hS S) S.mT S.k n)
local notation "Dat" => (LBond (oldSeq S n) → Mat)
local notation "Cc" => {c : Fin 4 × Site (nn (hS S) S.mT S.k (n + 1)) // c ∈ cO S n}

variable (mw : ℕ) (hmw : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)

local notation "T" => walkSeq S n mw hmw hC
local notation "E3" => (Form2 N (SequenceAverages.N0 T) × Form0 N (SequenceAverages.N0 T) ×
  Form1 N (SequenceAverages.N0 T))

/-- **The term of the current** `𝒥_κ(Φ) = 𝒥_{𝒯_κ(Φ)𝔰}` at `Mⁿ(𝐔)`, the second entry restricted to the region read by
`𝒯_κ`. -/
def jTerm {hM : 12 ≤ (T).L ^ (T).mM} {hR : 12 * (T).L ≤ (T).R}
    {ΩD : Set (Tor (ellT (T).L (T).mT))} {hD : GridDirichlet T hM hR ΩD} [Fact (S.IsWide ΩD)] {RW : ℕ}
    (ω : RWalk hD RW) (KT : Quad T N → E3 →L[ℂ] Dat) (Φ : Quad T N) : Dat →L[ℂ] Dat :=
  jop S n (RetainedUnit.Vq (hS S) S.mT S.k Φ.U n) (KT Φ (secondRest (enl ω.last.1 (ω.last.2 + 4)) Φ))

/-- At a quadruple at which `𝒯_κ` reads the second entry on its region, the term is the core's. -/
lemma jTerm_eq_core {hM : 12 ≤ (T).L ^ (T).mM} {hR : 12 * (T).L ≤ (T).R}
    {ΩD : Set (Tor (ellT (T).L (T).mT))} {hD : GridDirichlet T hM hR ΩD} [Fact (S.IsWide ΩD)] {RW : ℕ}
    (β : ℝ) (ω : RWalk hD RW) {KT : Quad T N → E3 →L[ℂ] Dat} {Φ : Quad T N}
    (hread : ∀ s, KT Φ s = KT Φ ((divKind (N := N) (S := T) β).rest (enl ω.last.1 (ω.last.2 + 4)) s)) :
    jTerm mw hmw hC ω KT Φ = jop S n (RetainedUnit.Vq (hS S) S.mT S.k Φ.U n) (KT Φ (Φ.K, Φ.ψ, Φ.p)) := by
  unfold jTerm
  rw [hread (Φ.K, Φ.ψ, Φ.p), secondRest_eq_rest β]


/-- **The terms of the current form a family** on the doubled walks: data to data, exponent `0`, rate `δ_T/4`. -/
theorem jTerm_family {hM : 12 ≤ (T).L ^ (T).mM} {hR : 12 * (T).L ≤ (T).R}
    {ΩD : Set (Tor (ellT (T).L (T).mT))} {hD : GridDirichlet T hM hR ΩD} [Fact (S.IsWide ΩD)] {RW : ℕ}
    (hn : n < S.k) (hlev : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l)
    (hR2 : 2 * S.L ≤ (T).R) (hRM : 2 * (S.L : ℝ) ≤ (((T).R * S.L ^ mw : ℕ) : ℝ)) (hML : S.L ^ 3 ≤ S.L ^ mw)
    (hRL : 16 * (T).L ≤ (T).R) (hRM1 : (T).L ≤ (T).R * (T).L ^ (T).mM) (hM3 : 3 ≤ (T).mM)
    {G : GaugeGroup N} {𝔔 : DomFamily (S := T) (hM := hM) (hR := hR) (N := N)} (β : ℝ)
    {J : Type} {ωT : J → RWalk hD RW} {bT : J → ℝ} {KT : J → Quad T N → E3 →L[ℂ] Dat} {CT' δT Kse Cq K C1 : ℝ}
    (hfT : IsWalkFamily G (divKind β) (dataKind T) 𝔔 CT' 0 δT ωT bT KT)
    (hvanT : ∀ t Φ s (c : LBond (oldSeq S n)), LayerBump.initialFine (oldSeq S n) c ∉ enl (S := T) (ωT t).first.1 0 →
      KT t Φ s c = 0)
    (hKse : 0 ≤ Kse) (hCq : 0 ≤ Cq) (hK : 0 ≤ K) (hC10 : 0 ≤ C1) (hδ : 0 < δT) (hδ1 : δT ≤ 1)
    (hk : 3 * (Real.log (T).L / (((T).R * (T).L ^ (T).mM : ℕ) : ℝ)) ≤ δT / 4)
    (hwbT : ∀ t Φ, Admissible hD RW 𝔔 (ωT t).X Φ → ∀ c' : LBond (oldSeq S n),
      LayerBump.initialFine (oldSeq S n) c' ∈ enl (S := T) (ωT t).first.1 ((ωT t).first.2 + 4) →
      ‖KT t Φ (secondRest (enl (ωT t).last.1 ((ωT t).last.2 + 4)) Φ) c'‖ ≤ bT t * Kse *
        ∑ y3 ∈ Finset.univ.filter (fun y' : Bp T => y'.1 ∈ enl (ωT t).last.1 ((ωT t).last.2 + 4)),
          Real.exp (-(δT * (ωT t).dist (LayerBump.initialFine (oldSeq S n) c') y3.1)) *
            vectorBlockSpacing T y3.1 ^ (-3 : ℤ))
    (hC1 : ∀ t, ∀ x ∈ SmallFieldBlocks.detB (T).toDomSeq,
      ∑ y3 ∈ Finset.univ.filter (fun y' : Bp T => y'.1 ∈ enl (ωT t).last.1 ((ωT t).last.2 + 4)),
        Real.exp (-(1 / 4 * δT * (T).dF x y3.1)) ≤ C1)
    (hU : ∀ t Φ, Admissible hD RW 𝔔 (ωT t).X Φ → ∀ c : Cc,
      LayerBump.initialFine (oldSeq S n) (lbc hn c) ∈ enl (S := T) (ωT t).first.1 0 →
      ‖qinvV S n (RetainedUnit.Vq (hS S) S.mT S.k Φ.U n) c.1‖ ≤ Cq ∧
      ∀ B B' : Fm, ‖Ct2bil (RetainedUnit.Vq (hS S) S.mT S.k Φ.U n) B B'
        (RetainedUnit.cm (hS S) S.mT S.k n c.1) c.1.1 (hS S)‖ ≤
        K * normC (RetainedUnit.cm (hS S) S.mT S.k n c.1) (hS S) c.1.1 B *
          normC (RetainedUnit.cm (hS S) S.mT S.k n c.1) (hS S) c.1.1 B')
    (hholo : ∀ t (U : Config N (SequenceAverages.N0 T))
      (v : Form1 N (SequenceAverages.N0 T) × Form2 N (SequenceAverages.N0 T) × Form0 N (SequenceAverages.N0 T) ×
        Form1 N (SequenceAverages.N0 T)) {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]
      (φ : W →L[ℂ] (Form1 N (SequenceAverages.N0 T) × Form2 N (SequenceAverages.N0 T) ×
        Form0 N (SequenceAverages.N0 T) × Form1 N (SequenceAverages.N0 T))),
      (∀ w, LieCQuad G (v + φ w)) → Admissible hD RW 𝔔 (ωT t).X (Quad.move U v) →
      ∀ c : Cc, LayerBump.initialFine (oldSeq S n) (lbc hn c) ∈ enl (S := T) (ωT t).first.1 0 →
        AnalyticAt ℂ (fun w => qinvV S n (RetainedUnit.Vq (hS S) S.mT S.k (Quad.move U (v + φ w)).U n) c.1) 0 ∧
        ∀ B X : Fm, AnalyticAt ℂ (fun w => Ct2bil (RetainedUnit.Vq (hS S) S.mT S.k (Quad.move U (v + φ w)).U n)
          B X (RetainedUnit.cm (hS S) S.mT S.k n c.1) c.1.1 (hS S)) 0) :
    let E0 := Real.exp ((2 * (12 * ((T).L : ℝ) ^ 4) + 12 * ((T).L : ℝ) ^ 4) / 4)
    let Cj := N * (16 * (Cq * K * (Kse * ((T).L : ℝ) ^ 12 * C1 * E0)))
    IsWalkFamily G (dataKind T) (dataKind T) 𝔔 (Cj * CT') 0 (δT / 4) (fun t => (ωT t).double)
      (fun t => Cj * bT t) (fun t Φ => jTerm mw hmw hC (ωT t) (KT t) Φ) := by
  intro E0 Cj
  have hroom : 4 * hS S + 2 ≤ nn (hS S) S.mT S.k n := by have := hlev n; omega
  have hCj : 0 ≤ Cj := by positivity
  have hfirst : ∀ t, (toDomainsDirichlet _ hM hR hD).InD (ωT t).first.1 := fun t =>
    ((ωT t).mem _ (ωT t).first_mem).1
  refine
    { b_nonneg := fun t => mul_nonneg hCj (hfT.b_nonneg t)
      reads_last := fun t Φ hadm ν => ?_
      vanishes_first := fun t Φ hadm ν y hy => ?_
      bound := fun t Φ hadm ν y hy => ?_
      local_quad := fun t Φ Φ' h => ?_
      holo := fun t U v W _ _ φ hlie hadm => ?_
      covariant := fun t Φ u hu hadm hadm' ν => ?_
      majorant := fun q r s hs => ?_ }
  · -- reads
    rw [RWalk.double_X] at hadm
    rw [RWalk.double_last]
    unfold jTerm
    refine jop_congr_data hn _ _ (enl (S := T) (ωT t).first.1 4) (fun c hw => ?_) fun c' hc' => ?_
    · have hx0 : LayerBump.initialFine (oldSeq S n) (lbc hn c) ∈ enl (S := T) (ωT t).first.1 0 := by
        by_contra h; exact hw (hvanT t Φ _ _ h)
      have hbox := box_of_lbc mw hmw hC hn hlev hD hR2 hRM hML (hfirst t) c hx0
      exact ⟨hbox, K, (hU t Φ hadm c hx0).2⟩
    · exact (if_pos (CoreLean.WalkFamilies.enl_mono (S := T) (ωT t).first.1 (Nat.le_add_left 4 _) hc')).symm
  · -- vanishes
    rw [RWalk.double_X] at hadm
    rw [RWalk.double_first] at hy
    exact jop_blk_zero mw hmw hC hn hlev hD hR2 hRM hML hRM1 (hfirst t) _ _ Φ.U ν
      (fun c hx0 => ⟨Cq, K, hU t Φ hadm c hx0⟩) (fun c' h => hvanT t Φ _ c' h) y
      (fun h => hy (CoreLean.WalkFamilies.enl_mono (S := T) (ωT t).first.1 (by omega) h))
  · -- bound
    rw [RWalk.double_X] at hadm
    rw [RWalk.double_last]
    have h := jop_blk_le mw hmw hC hn hlev hD hR2 hRM hML hRL hRM1 (ωT t) (hfirst t)
      (RetainedUnit.Vq (hS S) S.mT S.k Φ.U n) (KT t Φ (secondRest (enl (ωT t).last.1 ((ωT t).last.2 + 4)) Φ))
      Φ.U ν hCq hK (mul_nonneg (hfT.b_nonneg t) hKse) hδ hδ1 hk (hU t Φ hadm)
      (fun c' h => hvanT t Φ _ c' h) (hwbT t Φ hadm) (hC1 t) y
    rw [zpow_zero, mul_one]
    refine h.trans (le_of_eq ?_)
    simp only [Cj, E0]
    ring
  · -- locality
    rw [RWalk.double_X] at h
    unfold jTerm
    rw [secondRest_eqOn (last_plaquettes_sub_X hM3 (ωT t)) h, hfT.local_quad t Φ Φ' h]
    refine jop_congr_V hn _ _ _ fun c hw => ?_
    have hx0 : LayerBump.initialFine (oldSeq S n) (lbc hn c) ∈ enl (S := T) (ωT t).first.1 0 := by
      by_contra h'; exact hw (hvanT t Φ' _ _ h')
    have hbox := box_of_lbc mw hmw hC hn hlev hD hR2 hRM hML (hfirst t) c hx0
    have hX : enl (S := T) (ωT t).first.1 4 ⊆ (ωT t).X :=
      RWalk.enl_sub_X (ωT t) (ωT t).first_mem (by omega)
    have hVV : ∀ ν z, BondBc (RetainedUnit.cm (hS S) S.mT S.k n c.1) (hS S) c.1.1 ν z →
        RetainedUnit.Vq (hS S) S.mT S.k Φ.U n ν z = RetainedUnit.Vq (hS S) S.mT S.k Φ'.U n ν z := fun ν z hz =>
      Vq_local_blocks S hn.le hlev (Q := (ωT t).X) (fun κ x h1 h2 => (h.2.1 κ x h1 h2).1)
        (fun x hx => hX (hbox (Set.mem_biUnion (inBc_deltaP hz.1) hx)))
        (fun x hx => hX (hbox (Set.mem_biUnion (inBc_deltaP hz.2) hx)))
    refine ⟨?_, fun B X => Ct2bil_congr hroom hVV B X⟩
    show Ring.inverse (((2 * hS S + 1 : ℕ) : ℂ) • qc (RetainedUnit.Vq (hS S) S.mT S.k Φ.U n)
        (RetainedUnit.cm (hS S) S.mT S.k n c.1) c.1.1 (hS S)) =
      Ring.inverse (((2 * hS S + 1 : ℕ) : ℂ) • qc (RetainedUnit.Vq (hS S) S.mT S.k Φ'.U n)
        (RetainedUnit.cm (hS S) S.mT S.k n c.1) c.1.1 (hS S))
    rw [qc_local hroom hVV]
  · -- holomorphy
    rw [RWalk.double_X] at hadm
    set E := enl (ωT t).last.1 ((ωT t).last.2 + 4)
    have h1 : AnalyticAt ℂ (fun w : W => v + φ w) 0 := analyticAt_const.add (φ.analyticAt 0)
    have hs : AnalyticAt ℂ (fun w => secondRest E (Quad.move U (v + φ w))) 0 :=
      ((LinearMap.toContinuousLinearMap (restrictL (N := N) E)).analyticAt _).comp_of_eq h1 rfl
    have hw : AnalyticAt ℂ (fun w => KT t (Quad.move U (v + φ w)) (secondRest E (Quad.move U (v + φ w)))) 0 :=
      SFAnalytic.clm_apply_analyticAt (hfT.holo t U v φ hlie hadm) hs
    show AnalyticAt ℂ (fun w => jop S n (RetainedUnit.Vq (hS S) S.mT S.k (Quad.move U (v + φ w)).U n)
      (KT t (Quad.move U (v + φ w)) (secondRest E (Quad.move U (v + φ w))))) 0
    refine jop_analyticAt hn _ _ hw fun c => ?_
    by_cases hx0 : LayerBump.initialFine (oldSeq S n) (lbc hn c) ∈ enl (S := T) (ωT t).first.1 0
    · exact Or.inr (hholo t U v φ hlie hadm c hx0)
    · exact Or.inl fun w => hvanT t _ _ _ hx0
  · -- covariance
    rw [RWalk.double_X] at hadm hadm'
    unfold jTerm
    set sR := secondRest (enl (ωT t).last.1 ((ωT t).last.2 + 4)) Φ
    have e0 : secondRest (enl (ωT t).last.1 ((ωT t).last.2 + 4)) (Φ.gauge u) = (divKind β).act u sR :=
      secondRest_gauge β _ Φ u
    have e1 : KT t (Φ.gauge u) ((divKind β).act u sR) = (dataKind (oldSeq S n)).act u (KT t Φ sR) :=
      hfT.covariant t Φ u hu hadm hadm' sR
    have e2 : RetainedUnit.Vq (hS S) S.mT S.k (Φ.U.gauge u) n =
        (RetainedUnit.Vq (hS S) S.mT S.k Φ.U n).gauge (levelGauge S n u) := Vq_gauge_level S hn.le Φ.U u
    calc jop S n (RetainedUnit.Vq (hS S) S.mT S.k (Φ.U.gauge u) n)
          (KT t (Φ.gauge u) (secondRest (enl (ωT t).last.1 ((ωT t).last.2 + 4)) (Φ.gauge u)))
          ((dataKind (oldSeq S n)).act u ν)
        = jop S n ((RetainedUnit.Vq (hS S) S.mT S.k Φ.U n).gauge (levelGauge S n u))
          ((dataKind (oldSeq S n)).act u (KT t Φ sR)) ((dataKind (oldSeq S n)).act u ν) := by
          rw [e0, e1, e2]
      _ = (dataKind (oldSeq S n)).act u (jop S n (RetainedUnit.Vq (hS S) S.mT S.k Φ.U n) (KT t Φ sR) ν) :=
          jop_gauge hn hroom _ u _ ν
  · -- majorant
    have hs' : ∀ t ∈ s, (ωT t).first = (q, r) := fun t ht => by
      rw [← RWalk.double_first]; exact hs t ht
    have hT := hfT.majorant q r s hs'
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hT hCj


/-- **The sum of the terms of the current** at a quadruple admissible for every walk, where `(𝒯_κ)` expands `T`:
`Σ_κ𝒥_κ(Φ) = 𝒥_{T(K, ψ, p)}` at `Mⁿ(𝐔)`. -/
lemma jTerm_expansion {hM : 12 ≤ (T).L ^ (T).mM} {hR : 12 * (T).L ≤ (T).R}
    {ΩD : Set (Tor (ellT (T).L (T).mT))} {hD : GridDirichlet T hM hR ΩD} [Fact (S.IsWide ΩD)] {RW : ℕ}
    {G : GaugeGroup N} {𝔔 : DomFamily (S := T) (hM := hM) (hR := hR) (N := N)} (β : ℝ)
    {J : Type} {ωT : J → RWalk hD RW} {bT : J → ℝ} {KT : J → Quad T N → E3 →L[ℂ] Dat} {CT' δT : ℝ} {p : ℤ}
    (hfT : IsWalkFamily G (divKind β) (dataKind T) 𝔔 CT' p δT ωT bT KT) {Φ : Quad T N}
    (hadm : ∀ t, Admissible hD RW 𝔔 (ωT t).X Φ) {w : Dat} (hexp : HasSum (fun t => KT t Φ (Φ.K, Φ.ψ, Φ.p)) w) (ν : Dat) :
    HasSum (fun t => jTerm mw hmw hC (ωT t) (KT t) Φ ν) (jop S n (RetainedUnit.Vq (hS S) S.mT S.k Φ.U n) w ν) := by
  have he : (fun t => jTerm mw hmw hC (ωT t) (KT t) Φ) =
      fun t => jop S n (RetainedUnit.Vq (hS S) S.mT S.k Φ.U n) (KT t Φ (Φ.K, Φ.ψ, Φ.p)) :=
    funext fun t => jTerm_eq_core mw hmw hC β (ωT t) (hfT.reads_last t Φ (hadm t))
  rw [show (fun t => jTerm mw hmw hC (ωT t) (KT t) Φ ν) = fun t => (fun t => jTerm mw hmw hC (ωT t) (KT t) Φ) t ν
    from rfl, he]
  exact jop_hasSum S n _ hexp ν

end WalkFamilies
end CoreLean

end
