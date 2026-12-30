module

public import CoreLean.WilsonLoop.Core.WalkKernels
public import CoreLean.P3B22c
public import CoreLean.LPV2
public import CoreLean.AA6c
public import CoreLean.BGA3
public import CoreLean.RAF14
public import CoreLean.LADomGauge
public import CoreLean.LASELocal
public import CoreLean.RetainedBackgroundCurrentRemainder

@[expose] public section

/-!
# The move along a small form

Core `lem:component-weight`, proof, "the quadruples along the move". Let `U` be a gauge field whose plaquettes and current are small in the unit `a_n`, and
`H` a form with values in `𝔤^c` such that `a_n‖H‖`, `a_n²‖∇_U H‖`, and `a_n³‖D^*_U D_U H‖` are at most `ρ`. The quadruples
`(e^{ia₀zH}U, 0, 0, J(e^{ia₀zH}U))` are admissible for the local domains of the walks for `|z| < c/ρ`, by `lem:argument-admissible`(ii) and the expansion
of the current. So they form a move of the cost `2ρ/c` from the quadruple of `U` to that of `e^{ia₀H}U`.

* `norm_current_moveC_le`: the current along the move, in the unit `a`.
* `exists_walkMove_form`: the move.
* `walkMove_of_curve`: a holomorphic curve of forms gives a move.
* `WalkMove.gauge_of_admissible`: the gauge transformation which follows it.
-/

open Finset
open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages LatticePaths
  RetainedGauge RetainedUnit SequenceOperators CompressedInverse ConcretePairing RetainedSmallField RetainedVariational

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The current along the move** (`eq:current-expansion`, `eq:current-remainder`) at an interior bond of a set on which the bounds hold in the unit `a`. -/
theorem norm_current_moveC_le (hG : G.LieInput) (hcx : G.carrier ≤ G.complexified) {S : SeqDom} {Z : Set (Site (SequenceAverages.N0 S))}
    {U : Config N (SequenceAverages.N0 S)} (hU : ∀ μ x, U μ x ∈ G.carrier) {H : Form1 N (SequenceAverages.N0 S)} (hH : ∀ μ x, H μ x ∈ G.lieC)
    {a β r : ℝ} (ha : a0 S ≤ a) (hβ : 0 ≤ β) (hr : 0 ≤ r) (hβs : β ≤ 1 / (48 * Real.sqrt N)) (hrs : r ≤ 1 / (48 * Real.sqrt N))
    (hP : ∀ μ ν x, μ ≠ ν → PlaqIn Z μ ν x → hs ((plaq U μ ν x : Mat) - 1) ≤ β * (a0 S / a) ^ 2)
    (hHv : ∀ x ∈ Z, ∀ μ, a * ‖H μ x‖ ≤ r) (hHd : ∀ x ∈ Z, ∀ μ ν, a ^ 2 * ‖Dfw (PairConcrete.aC S) U ν (H μ) x‖ ≤ r)
    {μ : Fin 4} {x : Site (SequenceAverages.N0 S)} (hx : IsInteriorBond S Z μ x)
    (hJ : a ^ 3 * ‖current (PairConcrete.aC S) hG U μ x‖ ≤ β)
    (hD : a ^ 3 * ‖Ds2 (PairConcrete.aC S) U (D1 (PairConcrete.aC S) U H) μ x‖ ≤ r) :
    a ^ 3 * ‖current (PairConcrete.aC S) hG (AverageHolo.moveC U (PairConcrete.aC S • H)) μ x‖ ≤ β + (1 + 2560 * N) * r := by
  have hapos : 0 < a := (a0_pos S).trans_le ha
  have hsq : (1 : ℝ) ≤ Real.sqrt N := Real.one_le_sqrt.2 (by exact_mod_cast NeZero.one_le)
  have h48 : 1 / (48 * Real.sqrt N) ≤ 1 := (div_le_one (by positivity)).2 (by linarith only [hsq])
  have hcorner : ∀ ν, ν ≠ μ → ∀ y ∈ ({x, x - unit _ ν} : Finset (Site (SequenceAverages.N0 S))), PlaqIn Z μ ν y := by
    intro ν hν y hy
    rcases mem_pair_finset S hy with rfl | rfl
    · exact (hx.2 ν hν).1
    · exact (hx.2 ν hν).2
  have hAd : ∀ (g : (Mat)ˣ), g ∈ G.carrier → ∀ X : Mat, ‖Ad g X‖ ≤ 2 * ‖X‖ := fun g hg X => by
    rw [G.opNorm_Ad hg]; linarith only [norm_nonneg X]
  have hval : ∀ {y} (_ : y ∈ Z) (i), ‖H i y‖ ≤ 1 * r / a := fun hy i => by
    rw [one_mul, le_div_iff₀ hapos, mul_comm]; exact hHv _ hy i
  have hder : ∀ {y} (_ : y ∈ Z) (i ν), ‖Dfw (PairConcrete.aC S) U ν (H i) y‖ ≤ 1 ^ 2 * r / a ^ 2 := fun hy i ν => by
    rw [one_pow, one_mul, le_div_iff₀ (by positivity), mul_comm]; exact hHd _ hy i ν
  have h := moved_current_bound hG (a0_pos S) ha le_rfl hr hβ (by rwa [one_pow, one_mul]) (by rwa [one_mul]) U (fun i y => hcx (hU i y)) H hH μ x
    (fun ν hν y hy => by
      have hp := hcorner ν hν y hy
      rw [one_pow, one_mul]
      exact hP ν μ y hν ⟨hp.1, hp.2.2.1, hp.2.1, by rw [add_right_comm]; exact hp.2.2.2⟩)
    (fun ν hν y hy => ⟨hval (hcorner ν hν y hy).1 ν, hval (hcorner ν hν y hy).1 μ, hval (hcorner ν hν y hy).2.2.1 μ, hval (hcorner ν hν y hy).2.1 ν⟩)
    (fun ν _ y _ X => ⟨hAd _ (hU ν y) X, hAd _ (hU μ y) X⟩)
    (fun ν _ X => hAd _ (by
      change (U ν (x - unit _ ν))⁻¹ ∈ G.carrier
      exact G.carrier.inv_mem (hU ν _)) X)
    (fun ν hν y hy => ⟨hder (hcorner ν hν y hy).1 μ ν, hder (hcorner ν hν y hy).1 ν μ⟩)
    (fun ν hν => hder (hcorner ν hν (x - unit _ ν) (by simp)).1 ν ν) hJ hD
  rw [← expMul_eq_moveC]
  refine h.trans ?_
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have h1 : r * (r + β) ≤ r * 2 := mul_le_mul_of_nonneg_left (by linarith only [hβs, hrs, h48]) hr
  have h2 : r ^ 3 ≤ r := by
    have : r ^ 2 ≤ 1 := pow_le_one₀ hr (hrs.trans h48)
    calc r ^ 3 = r * r ^ 2 := by ring
      _ ≤ r * 1 := mul_le_mul_of_nonneg_left this hr
      _ = r := mul_one r
  have h3 : ((1 : ℝ) + 1 ^ 2) * 1 ^ 2 * r * (r + β) + 1 ^ 3 * r ^ 3 ≤ 5 * r := by linarith only [h1, h2]
  have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 512 * N)
  linarith only [h4]

/-- **A holomorphic curve of quadruples is a move**: the forms `A_t`, `K_t`, `ψ_t`, `p_t`, with values in `𝔤^c`, are holomorphic in `t`, and the quadruple
`(e^{ia₀A_t}U, K_t, ψ_t, p_t)` is admissible for `|t| < T`. -/
theorem walkMove_of_curve (hG : G.LieInput) {T : SeqDom} {hM : 12 ≤ T.L ^ T.mM} {hR : 12 * T.L ≤ T.R} {ΩD : Set (Tor (ellT T.L T.mT))}
    {hD : GridDirichlet T hM hR ΩD} {RW : ℕ} {𝔔 : DomFamily (S := T) (hM := hM) (hR := hR) (N := N)} {X : Set (Site (SequenceAverages.N0 T))}
    (U : Config N (SequenceAverages.N0 T)) (A : ℂ → Form1 N (SequenceAverages.N0 T)) (K : ℂ → Form2 N (SequenceAverages.N0 T))
    (ψ : ℂ → Form0 N (SequenceAverages.N0 T)) (p : ℂ → Form1 N (SequenceAverages.N0 T)) {τ : ℝ} (hτ : 1 < τ)
    (hAc : ∀ t μ x, A t μ x ∈ G.lieC) (hKc : ∀ t μ ν x, K t μ ν x ∈ G.lieC) (hψc : ∀ t x, ψ t x ∈ G.lieC) (hpc : ∀ t μ x, p t μ x ∈ G.lieC)
    (hAa : ∀ t, AnalyticAt ℂ A t) (hKa : ∀ t, AnalyticAt ℂ K t) (hψa : ∀ t, AnalyticAt ℂ ψ t) (hpa : ∀ t, AnalyticAt ℂ p t)
    (hadm : ∀ t : ℂ, ‖t‖ < τ → Admissible hD RW 𝔔 X ⟨AverageHolo.moveC U (PairConcrete.aC T • A t), K t, ψ t, p t⟩) {Φ Φ' : Quad T N}
    (h0 : Φ.EqOn ⟨AverageHolo.moveC U (PairConcrete.aC T • A 0), K 0, ψ 0, p 0⟩ X)
    (h1 : Φ'.EqOn ⟨AverageHolo.moveC U (PairConcrete.aC T • A 1), K 1, ψ 1, p 1⟩ X) : WalkMove hD RW hG 𝔔 X Φ Φ' (2 / τ) := by
  have hw : ∀ t, pt hG U (projQC hG (A t, K t, ψ t, p t)) = ⟨AverageHolo.moveC U (PairConcrete.aC T • A t), K t, ψ t, p t⟩ := fun t =>
    congrArg (Quad.move U) (liftQ_projQ hG ⟨hAc t, hKc t, hψc t, hpc t⟩)
  refine WalkMove.move U (fun t => projQC hG (A t, K t, ψ t, p t)) hτ (fun t _ => ?_) (fun t ht => ?_) ?_ ?_
  · exact ((projQC hG).analyticAt _).comp ((hAa t).prod ((hKa t).prod ((hψa t).prod (hpa t))))
  · rw [hw t]; exact hadm t (mem_ball_zero_iff.1 ht)
  · rw [hw 0]; exact h0
  · rw [hw 1]; exact h1

/-- **The gauge transformation after a move** (Core, `lem:component-weight`, proof): if the quadruple of `V` is admissible on `X` and `V'` is the transform of `V`
by a transformation `u` with values in `G` which is `ρ`-close to the identity on `X`, then the quadruple of `V'` is reached at the additional cost `4ρ`, and
it is admissible. The currents of `V'` and of the transform need to agree on the bonds of `X` only. -/
theorem WalkMove.gauge_of_admissible {hG : G.LieInput} (hcx : G.carrier ≤ G.complexified) {T : SeqDom} {hM : 12 ≤ T.L ^ T.mM} {hR : 12 * T.L ≤ T.R}
    {ΩD : Set (Tor (ellT T.L T.mT))} [Fact (T.IsWide ΩD)] {hD : GridDirichlet T hM hR ΩD} {RW RW' RX n : ℕ} {ccube cE cGam cGam' γ β : ℝ} {X : Set (Site (SequenceAverages.N0 T))}
    (hloc : IsLocalDomains G (QGamXT (hM := hM) (hR := hR) (N := N) G ccube cE RX cGam RW n cGam' γ β))
    {Φ : Quad T N} {V V' : Config N (SequenceAverages.N0 T)} {ε ρ : ℝ} {u : Site (SequenceAverages.N0 T) → (Mat)ˣ} (hu : ∀ x, u x ∈ G.carrier)
    (hV : Admissible hD RW' (QGamXT (hM := hM) (hR := hR) (N := N) G ccube cE RX cGam RW n cGam' γ β) X ⟨V, 0, 0, current (PairConcrete.aC T) hG V⟩)
    (h : WalkMove hD RW' hG (QGamXT (hM := hM) (hR := hR) (N := N) G ccube cE RX cGam RW n cGam' γ β) X Φ ⟨V, 0, 0, current (PairConcrete.aC T) hG V⟩ ε)
    (hρ : ∀ x ∈ X, ‖((u x : (Mat)ˣ) : Mat) - 1‖ ≤ ρ)
    (hVV : ∀ μ x, x ∈ X → x + unit _ μ ∈ X → V' μ x = V.gauge u μ x ∧
      current (PairConcrete.aC T) hG V' μ x = current (PairConcrete.aC T) hG (V.gauge u) μ x) :
    Admissible hD RW' (QGamXT (hM := hM) (hR := hR) (N := N) G ccube cE RX cGam RW n cGam' γ β) X ⟨V', 0, 0, current (PairConcrete.aC T) hG V'⟩ ∧
    WalkMove hD RW' hG (QGamXT (hM := hM) (hR := hR) (N := N) G ccube cE RX cGam RW n cGam' γ β) X Φ ⟨V', 0, 0, current (PairConcrete.aC T) hG V'⟩ (ε + 4 * ρ) := by
  have hg : (⟨V', 0, 0, current (PairConcrete.aC T) hG V'⟩ : Quad T N).EqOn ((⟨V, 0, 0, current (PairConcrete.aC T) hG V⟩ : Quad T N).gauge u) X := by
    refine ⟨fun x _ => ?_, fun μ x hx hx' => ⟨(hVV μ x hx hx').1, (hVV μ x hx hx').2.trans ?_⟩, fun μ ν x _ _ _ _ => ?_⟩
    · change (0 : Mat) = Ad (u x) 0
      simp only [Ad, mul_zero, zero_mul]
    · rw [current_gauge_of_mem_carrier (PairConcrete.aC T) hG V hu]
      rfl
    · change (0 : Mat) = Ad (u x) 0
      simp only [Ad, mul_zero, zero_mul]
  have hVu := admissible_QGamXT_gauge hG hcx hu hV
  exact ⟨GridMaps.admissible_of_eqOn hloc ⟨fun x hx => (hg.1 x hx).symm, fun μ x hx hx' => ⟨(hg.2.1 μ x hx hx').1.symm, (hg.2.1 μ x hx hx').2.symm⟩,
    fun μ ν x h1 h2 h3 h4 => (hg.2.2 μ ν x h1 h2 h3 h4).symm⟩ hVu, h.trans (WalkMove.gauge u hV hu hVu hρ hg)⟩

/-- The spacing of a point of `Ω_n` lies between `a_n` and `L a_n` if `Ω_{n+2} = ∅`. -/
theorem spacing_mem_of_mem (S : SeqDom) {n : ℕ} (hΩ : S.Ω (n + 2) = ∅) {x : Site (SequenceAverages.N0 S)} (hx : x ∈ S.toDomSeq.Ω n) :
    sp S.L S.k n ≤ vectorBlockSpacing S x ∧ vectorBlockSpacing S x ≤ S.L * sp S.L S.k n := by
  have h1 : n ≤ S.toDomSeq.sc x := (S.toDomSeq.mem_iff x n).1 hx
  have h2 : S.toDomSeq.sc x ≤ n + 1 := by
    by_contra h
    have h3 : x ∈ S.toDomSeq.Ω (n + 2) := (S.toDomSeq.mem_iff x (n + 2)).2 (by omega)
    rw [S.mem_toDomSeq_Ω, hΩ] at h3
    exact h3
  rw [vectorBlockSpacing_eq_sp]
  refine ⟨S.sp_mono h1, (S.sp_mono h2).trans (le_of_eq ?_)⟩
  simp only [sp, pow_succ]
  ring

/-- **The current of an admissible quadruple `(V, 0, 0, J)`** may be replaced on the bonds of `X` by any function with the bound of `𝔔^γ_v`: the other
conditions of `𝔔_{ΓX}` read the configuration only. -/
theorem admissible_of_current {S : SeqDom} {n mw RW RW' RX : ℕ} {hmw : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw}
    {hM : 12 ≤ (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM} {hR : 12 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R}
    {ΩD : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))} {hD : GridDirichlet (walkSeq S n mw hmw hC) hM hR ΩD}
    {G : GaugeGroup N} {ccube cE cGam cGam' γ β : ℝ} {X : Set (Site (SequenceAverages.N0 S))} {V : Config N (SequenceAverages.N0 S)}
    {p₀ p : Form1 N (SequenceAverages.N0 S)}
    (h : Admissible hD RW' (QGamXT (hM := hM) (hR := hR) (N := N) G ccube cE RX cGam RW n cGam' γ β) X (⟨V, 0, 0, p₀⟩ : Quad (walkSeq S n mw hmw hC) N))
    {c : ℝ} (hc : 0 ≤ c) (hcγ : c < γ) (hp : ∀ μ x, x ∈ X → x + unit _ μ ∈ X → sp S.L S.k n ^ 3 * ‖p μ x‖ ≤ c) :
    Admissible hD RW' (QGamXT (hM := hM) (hR := hR) (N := N) G ccube cE RX cGam RW n cGam' γ β) X (⟨V, 0, 0, p⟩ : Quad (walkSeq S n mw hmw hC) N) := by
  intro q r hq hr hX
  obtain ⟨h1, h2⟩ := h q r hq hr hX
  refine ⟨?_, ?_⟩
  · simp only [QGam', QGam, QY] at h1 ⊢
    split_ifs at h1 ⊢ <;> exact h1
  · unfold QvT at h2 ⊢
    split_ifs at h2 ⊢ with hr0
    swap
    · trivial
    subst hr0
    refine ⟨h2.1, lt_of_le_of_lt ?_ hcγ⟩
    have hspq := Lattices.sp_pos S.Lpos (k := S.k) (q.1 : ℕ)
    have hsup : supIn (S := walkSeq S n mw hmw hC) p (bondIn (enl q 9)) ≤ c / sp S.L S.k q.1 ^ 3 := by
      refine Real.sSup_le (fun y ⟨a, ha, hya⟩ => ?_) (by positivity)
      rw [← hya, le_div_iff₀ (by positivity), mul_comm]
      exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hspq.le (S.sp_mono (scale_le_of_InD hD hq)) 3) (norm_nonneg _)).trans
        (hp a.1 a.2 (hX ha.1) (hX ha.2))
    have e3 : sp S.L S.k q.1 ^ 3 * (c / sp S.L S.k q.1 ^ 3) = c := by field_simp
    unfold vxSize
    calc _ ≤ 0 + 0 + c := by
          refine add_le_add (add_le_add ?_ ?_) ?_
          · exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (add_nonpos (supIn_zero (N := N) _) (holdIn_zero (N := N) _ _ _ _ _))
          · exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (add_nonpos (supIn_zero (N := N) _) (holdIn_zero (N := N) _ _ _ _ _))
          · rw [← e3]; exact mul_le_mul_of_nonneg_left hsup (pow_nonneg hspq.le 3)
      _ = c := by ring

/-- **The move along a small form** (Core, `lem:component-weight`, proof, "the quadruples along the move"). The constants `c'₅`, `B'₂`, `m₁` are those of
`lem:argument-admissible`(ii). On a union `Y` of cubes of `π_n` with `Y^∼ ⊂ Ω_n` let the gauge field `U` have plaquettes of at most `b(a₀/a_n)²` and a
current of at most `b a_n^{-3}`, and let `H`, with values in `𝔤^c`, satisfy the bounds with `ρ` in the unit `a_n` on `Z`. If `ρ` is less than
`c = min(1/(48√N), c'_Γ/(8L⁴), γ/(64L⁶(1 + 2560N)))`, the quadruples of `e^{ia₀zH}U`, `|z| < c/ρ`, form a move from the quadruple of `U` to that of
`e^{ia₀H}U` on every set `X ⊂ Y` whose bonds are interior bonds of a set `Z`, `Y ⊂ Z ⊂ Y^∼`, on which the bounds of `H` hold. -/
theorem exists_walkMove_form (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set (Mat)ˣ))
    (R₀ : SeqDom) (hR₀ : 28 ≤ R₀.L) :
    ∃ (c5' B2' : ℝ) (m₁ : ℕ), 0 < c5' ∧ 0 ≤ B2' ∧
    ∀ (S : SeqDom) (n : ℕ), S.L = R₀.L → n < S.k → S.Ω (n + 2) = ∅ → 10 * S.L ^ S.mM < S.L ^ S.mT →
    ∀ (mw RW : ℕ) (hmw : mw ≤ (oldSeq S n).mM), (20 + 2 * RW) * S.L * S.L ^ mw ≤ S.L ^ S.mM → 6 * S.L * (21 * S.L) * S.L ^ m₁ ≤ S.L ^ mw →
    ∀ (hC : RetainedBaseCells (oldSeq S n) mw) (hM : 12 ≤ (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM)
      (hR : 12 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R)
      {ΩD : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))} (hD : GridDirichlet (walkSeq S n mw hmw hC) hM hR ΩD) [Fact (S.IsWide ΩD)],
    ∀ (ccube cE cGam cGam' γ β : ℝ) (RX : ℕ), 0 < cGam' → cGam' ≤ cGam → cGam ≤ cE → cE ≤ ccube → ccube ≤ 1 / 48 → 0 < γ → 0 < β → β < 1 →
    ∀ (Y : Set (Tor (ellT S.L S.mT))), IsCubeUnion S (gridSide S (S.L ^ S.mM) n) Y →
      RetainedSmallField.fineSet S (tilde S (gridSide S (S.L ^ S.mM) n) Y) ⊆ S.toDomSeq.Ω n →
    ∀ (Wₛ : Set (Site (SequenceAverages.N0 S))), IsWalkSupport S n mw RW ΩD Wₛ →
    ∀ (Z : Set (Site (SequenceAverages.N0 S))), RetainedSmallField.fineSet S (Y ∩ latSupport S Wₛ) ⊆ Z → Z ⊆ RetainedSmallField.fineSet S (tilde S (gridSide S (S.L ^ S.mM) n) Y ∩ latSupport S Wₛ) →
    ∀ (U : Config N (SequenceAverages.N0 S)) (H : Form1 N (SequenceAverages.N0 S)) (b ρ : ℝ), 0 ≤ b → 0 < ρ →
      (∀ μ x, U μ x ∈ G.carrier) → (∀ μ x, H μ x ∈ G.lieC) →
      (∀ μ ν x, μ ≠ ν → PlaqIn (RetainedSmallField.fineSet S (tilde S (gridSide S (S.L ^ S.mM) n) Y ∩ latSupport S Wₛ)) μ ν x →
        hs ((plaq U μ ν x : Mat) - 1) ≤ b * (a0 S / sp S.L S.k n) ^ 2) →
      (∀ μ x, IsInteriorBond S (RetainedSmallField.fineSet S (tilde S (gridSide S (S.L ^ S.mM) n) Y ∩ latSupport S Wₛ)) μ x →
        sp S.L S.k n ^ 3 * ‖current (PairConcrete.aC S) hG U μ x‖ ≤ b) →
      (∀ x ∈ Z, ∀ μ, sp S.L S.k n * ‖H μ x‖ ≤ ρ) →
      (∀ x ∈ Z, ∀ μ ν, sp S.L S.k n ^ 2 * ‖Dfw (PairConcrete.aC S) U ν (H μ) x‖ ≤ ρ) →
      (∀ μ x, IsInteriorBond S Z μ x →
        sp S.L S.k n ^ 3 * ‖Ds2 (PairConcrete.aC S) U (D1 (PairConcrete.aC S) U H) μ x‖ ≤ ρ) →
      ((2 * RW + 20) * S.L * (S.L : ℝ) ^ mw + 2 * (S.L : ℝ) ^ m₁) * ((S.L : ℝ) ^ 3 * b) ≤ c5' →
      2 * (S.L : ℝ) ^ 2 * B2' * ((2 * RW + 20) * S.L * (S.L : ℝ) ^ mw + 2 * (S.L : ℝ) ^ m₁) * ((S.L : ℝ) ^ 3 * b) ≤ cGam' / 2 →
      64 * (S.L : ℝ) ^ 6 * b ≤ γ → b ≤ 1 / (48 * Real.sqrt N) →
    ∀ c : ℝ, c = min (1 / (48 * Real.sqrt N)) (min (cGam' / (8 * (S.L : ℝ) ^ 4)) (γ / (64 * (S.L : ℝ) ^ 6 * (1 + 2560 * N)))) → ρ < c →
    IsLocalDomains G (QGamXT (S := walkSeq S n mw hmw hC) (hM := hM) (hR := hR) (N := N) G ccube cE RX cGam RW n cGam' γ β) →
    ∀ X ⊆ RetainedSmallField.fineSet S Y, (∀ μ x, x ∈ X → x + unit _ μ ∈ X → IsInteriorBond S Z μ x) →
      Admissible hD RW (QGamXT (hM := hM) (hR := hR) (N := N) G ccube cE RX cGam RW n cGam' γ β) X (⟨AverageHolo.moveC U (PairConcrete.aC S • H), 0, 0,
        current (PairConcrete.aC S) hG (AverageHolo.moveC U (PairConcrete.aC S • H))⟩ : Quad (walkSeq S n mw hmw hC) N) ∧
      WalkMove (S := walkSeq S n mw hmw hC) hD RW hG (QGamXT (hM := hM) (hR := hR) (N := N) G ccube cE RX cGam RW n cGam' γ β) X
        ⟨U, 0, 0, current (PairConcrete.aC S) hG U⟩
        ⟨AverageHolo.moveC U (PairConcrete.aC S • H), 0, 0, current (PairConcrete.aC S) hG (AverageHolo.moveC U (PairConcrete.aC S • H))⟩
        (2 / (c / ρ)) := by
  obtain ⟨c5', B2', m₁, hc5, hB2, hAA⟩ := argument_admissible_ii_T G hG hGc hconn R₀ hR₀
  refine ⟨c5', B2', m₁, hc5, hB2, ?_⟩
  intro S n hSL hn hΩ hmT mw RW hmw hsz h126 hC hM hR ΩD hD _ ccube cE cGam cGam' γ β RX hc0 hc1 hc2 hc3 hc48 hγ hβ hβ1 Y hY hYΩ Wₛ hWs Z hYZ hsub U H b ρ hb hρ
    hU hH hP hJ hHv hHd hDD n1 n2 n3 hb48 c hc hρc hloc X hXY hXi
  have hcx : G.carrier ≤ G.complexified := AverageHolo.carrier_le_complexified G hGc hconn
  set a := sp S.L S.k n with ha
  have hapos : 0 < a := Lattices.sp_pos S.Lpos n
  have ha0 : a0 S ≤ a := by
    have : sp S.L S.k 0 = a0 S := by simp only [sp, a0, pow_zero, one_mul]
    exact this ▸ S.sp_mono (Nat.zero_le n)
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hL0 : (0 : ℝ) < S.L := zero_lt_one.trans_le hL1
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hsp : ∀ x ∈ RetainedSmallField.fineSet S (tilde S (gridSide S (S.L ^ S.mM) n) Y ∩ latSupport S Wₛ), a ≤ vectorBlockSpacing S x ∧ vectorBlockSpacing S x ≤ S.L * a :=
    fun x hx => spacing_mem_of_mem S hΩ (hYΩ hx.1)
  have hsqrt : 0 < Real.sqrt N := Real.sqrt_pos.2 (by exact_mod_cast NeZero.pos N)
  have hc01 : c ≤ 1 / (48 * Real.sqrt N) := hc ▸ min_le_left _ _
  have hc02 : c ≤ cGam' / (8 * (S.L : ℝ) ^ 4) := hc ▸ (min_le_right _ _).trans (min_le_left _ _)
  have hc03 : c ≤ γ / (64 * (S.L : ℝ) ^ 6 * (1 + 2560 * N)) := hc ▸ (min_le_right _ _).trans (min_le_right _ _)
  have hT : 1 < c / ρ := (one_lt_div hρ).2 hρc
  have hUc : ∀ (t : ℂ) μ x, AverageHolo.moveC U (PairConcrete.aC S • (t • H)) μ x ∈ G.complexified := fun t μ x => by
    rw [← expMul_eq_moveC]
    exact expMul_mem _ hG (fun i y => hcx (hU i y)) (fun i y => (GaugeGroup.lieCSubmodule hG).smul_mem t (hH i y)) μ x
  -- the coordinates of the move
  let p : ℂ → Form1 N (SequenceAverages.N0 S) := fun t μ x =>
    if IsInteriorBond S Z μ x then current (PairConcrete.aC S) hG (AverageHolo.moveC U (PairConcrete.aC S • (t • H))) μ x else 0
  have hp : ∀ t μ x, p t μ x ∈ G.lieC := fun t μ x => by
    simp only [p]
    split_ifs
    · exact current_mem _ hG (hUc t) μ x
    · exact (GaugeGroup.lieCSubmodule hG).zero_mem
  have h1 : ∀ t : ℂ, AnalyticAt ℂ (fun t : ℂ => t • H) t := fun t => analyticAt_id.smul analyticAt_const
  have hpa : ∀ t, AnalyticAt ℂ p t := fun t => by
    have h2 : AnalyticAt ℂ (fun t : ℂ => current (PairConcrete.aC S) hG (AverageHolo.moveC U (PairConcrete.aC S • (t • H)))) t :=
      complexCurrent_analyticAt_of_links S hG _ t fun i y =>
        (RelativeAverage.moveC_analyticAt U (PairConcrete.aC S • (t • H)) i y).comp_of_eq ((h1 t).fun_const_smul (c := PairConcrete.aC S)) rfl
    refine analyticAt_pi_iff.2 fun μ => analyticAt_pi_iff.2 fun x => by
      by_cases hi : IsInteriorBond S Z μ x
      · have h4 := analyticAt_pi_iff.1 (analyticAt_pi_iff.1 h2 μ) x
        refine h4.congr (Filter.Eventually.of_forall fun s => ?_)
        exact (ite_eq_left hi).symm
      · refine analyticAt_const (v := (0 : Mat)).congr (Filter.Eventually.of_forall fun s => ?_)
        exact (ite_eq_right hi).symm
  -- the bounds along the move
  have hadm : ∀ t : ℂ, ‖t‖ < c / ρ → Admissible hD RW (QGamXT (hM := hM) (hR := hR) (N := N) G ccube cE RX cGam RW n cGam' γ β) X
      (⟨AverageHolo.moveC U (PairConcrete.aC S • (t • H)), 0, 0, p t⟩ : Quad (walkSeq S n mw hmw hC) N) := by
    intro t ht
    set r := ‖t‖ * ρ with hr
    have hr0 : 0 ≤ r := by positivity
    have hrc : r < c := by rwa [lt_div_iff₀ hρ] at ht
    have hsm : ∀ {y q : ℝ}, 0 ≤ q → q * y ≤ ρ → q * (‖t‖ * y) ≤ r := fun {y q} _ h => by
      calc q * (‖t‖ * y) = ‖t‖ * (q * y) := by ring
        _ ≤ r := mul_le_mul_of_nonneg_left h (norm_nonneg t)
    have hv : ∀ x ∈ Z, ∀ μ, a * ‖(t • H) μ x‖ ≤ r := fun x hx μ => by
      rw [Pi.smul_apply, Pi.smul_apply, norm_smul]
      exact hsm hapos.le (hHv x hx μ)
    have hd : ∀ x ∈ Z, ∀ μ ν, a ^ 2 * ‖Dfw (PairConcrete.aC S) U ν ((t • H) μ) x‖ ≤ r := fun x hx μ ν => by
      rw [Dfw_smul_form, norm_smul]
      exact hsm (by positivity) (hHd x hx μ ν)
    have hcur : ∀ μ x, IsInteriorBond S Z μ x →
        a ^ 3 * ‖current (PairConcrete.aC S) hG (AverageHolo.moveC U (PairConcrete.aC S • (t • H))) μ x‖ ≤ b + (1 + 2560 * N) * r := fun μ x hx =>
      norm_current_moveC_le hG hcx hU (H := t • H) (fun i y => (GaugeGroup.lieCSubmodule hG).smul_mem t (hH i y)) ha0 hb hr0 hb48 (hrc.le.trans hc01)
        (fun i j y hij hy => hP i j y hij ⟨hsub hy.1, hsub hy.2.1, hsub hy.2.2.1, hsub hy.2.2.2⟩) hv hd hx
        (hJ μ x ⟨⟨hsub hx.1.1, hsub hx.1.2⟩, fun ν hν => ⟨⟨hsub (hx.2 ν hν).1.1, hsub (hx.2 ν hν).1.2.1, hsub (hx.2 ν hν).1.2.2.1, hsub (hx.2 ν hν).1.2.2.2⟩,
          ⟨hsub (hx.2 ν hν).2.1, hsub (hx.2 ν hν).2.2.1, hsub (hx.2 ν hν).2.2.2.1, hsub (hx.2 ν hν).2.2.2.2⟩⟩⟩)
        (by
          rw [D1_smul_form, Ds2_smul, Pi.smul_apply, Pi.smul_apply, norm_smul]
          exact hsm (by positivity) (hDD μ x hx))
    set R := b + (1 + 2560 * N) * r with hRdef
    have hR0 : 0 ≤ R := by positivity
    -- the bounds in the unit of the layer
    have hcube : ∀ x ∈ RetainedSmallField.fineSet S (tilde S (gridSide S (S.L ^ S.mM) n) Y ∩ latSupport S Wₛ), ∀ {y q : ℝ}, 0 ≤ y → a ^ 3 * y ≤ q →
        vectorBlockSpacing S x ^ 3 * y ≤ (S.L : ℝ) ^ 3 * q := fun x hx y q hy h => by
      calc vectorBlockSpacing S x ^ 3 * y ≤ (S.L * a) ^ 3 * y :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (vectorBlockSpacing_pos S x).le (hsp x hx).2 3) hy
        _ = (S.L : ℝ) ^ 3 * (a ^ 3 * y) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)
    have o1 : ∀ μ ν x, μ ≠ ν → PlaqIn (RetainedSmallField.fineSet S (tilde S (gridSide S (S.L ^ S.mM) n) Y ∩ latSupport S Wₛ)) μ ν x →
        hs ((plaq U μ ν x : Mat) - 1) ≤ (S.L : ℝ) ^ 3 * b * (a0 S / vectorBlockSpacing S x) ^ 2 := fun μ ν x hμν hx => by
      refine (hP μ ν x hμν hx).trans ?_
      have hv0 := vectorBlockSpacing_pos S x
      have h1 : a0 S / a ≤ S.L * (a0 S / vectorBlockSpacing S x) := by
        rw [mul_div_assoc', div_le_div_iff₀ hapos hv0]
        calc a0 S * vectorBlockSpacing S x ≤ a0 S * (S.L * a) := mul_le_mul_of_nonneg_left (hsp x hx.1).2 (a0_pos S).le
          _ = S.L * a0 S * a := by ring
      have h2 : (a0 S / a) ^ 2 ≤ (S.L * (a0 S / vectorBlockSpacing S x)) ^ 2 := pow_le_pow_left₀ (div_nonneg (a0_pos S).le hapos.le) h1 2
      calc b * (a0 S / a) ^ 2 ≤ b * (S.L * (a0 S / vectorBlockSpacing S x)) ^ 2 := mul_le_mul_of_nonneg_left h2 hb
        _ = (S.L : ℝ) ^ 2 * (b * (a0 S / vectorBlockSpacing S x) ^ 2) := by ring
        _ ≤ (S.L : ℝ) ^ 3 * (b * (a0 S / vectorBlockSpacing S x) ^ 2) := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL1 (by norm_num)) (by positivity)
        _ = _ := by ring
    have o3 : ∀ x ∈ RetainedSmallField.fineSet S (Y ∩ latSupport S Wₛ), vectorBlockSpacing S x * ‖fun μ => (t • H) μ x‖ +
        vectorBlockSpacing S x ^ 2 * ‖fun q : Fin 4 × Fin 4 => Transports.gradU (PairConcrete.aC S) U (t • H) q x‖ ≤ 2 * (S.L : ℝ) ^ 2 * r := fun x hx => by
      have hv0 := vectorBlockSpacing_pos S x
      have hvL := (hsp x (hsub (hYZ hx))).2
      have h1 : ‖fun μ => (t • H) μ x‖ ≤ r / a := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun μ => by
        rw [le_div_iff₀ hapos, mul_comm]; exact hv x (hYZ hx) μ
      have h2 : ‖fun q : Fin 4 × Fin 4 => Transports.gradU (PairConcrete.aC S) U (t • H) q x‖ ≤ r / a ^ 2 := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun q => by
        rw [le_div_iff₀ (by positivity), mul_comm]; exact hd x (hYZ hx) q.2 q.1
      have h3 : vectorBlockSpacing S x * ‖fun μ => (t • H) μ x‖ ≤ S.L * r := by
        calc _ ≤ (S.L * a) * (r / a) := mul_le_mul hvL h1 (norm_nonneg _) (by positivity)
          _ = S.L * r := by field_simp
      have h4 : vectorBlockSpacing S x ^ 2 * ‖fun q : Fin 4 × Fin 4 => Transports.gradU (PairConcrete.aC S) U (t • H) q x‖ ≤ (S.L : ℝ) ^ 2 * r := by
        calc _ ≤ (S.L * a) ^ 2 * (r / a ^ 2) := mul_le_mul (pow_le_pow_left₀ hv0.le hvL 2) h2 (norm_nonneg _) (by positivity)
          _ = (S.L : ℝ) ^ 2 * r := by field_simp
      have h5 : (S.L : ℝ) * r ≤ (S.L : ℝ) ^ 2 * r := mul_le_mul_of_nonneg_right (by simpa only [pow_one] using pow_le_pow_right₀ hL1 (by norm_num : 1 ≤ 2)) hr0
      linarith only [h3, h4, h5]
    have hpb : ∀ x ∈ RetainedSmallField.fineSet S (tilde S (gridSide S (S.L ^ S.mM) n) Y ∩ latSupport S Wₛ), ∀ μ, vectorBlockSpacing S x ^ 3 * ‖p t μ x‖ ≤ (S.L : ℝ) ^ 3 * R :=
      fun x hx μ => by
        by_cases hi : IsInteriorBond S Z μ x
        · rw [show p t μ x = _ from ite_eq_left hi]
          exact hcube x hx (norm_nonneg _) (hcur μ x hi)
        · rw [show p t μ x = 0 from ite_eq_right hi, norm_zero, mul_zero]
          positivity
    -- the numbers
    have hL4 : (S.L : ℝ) ^ 2 * (2 * (S.L : ℝ) ^ 2 * r) ≤ cGam' / 4 := by
      have h1 := (le_div_iff₀ (by positivity)).1 (hrc.le.trans hc02)
      linarith only [h1]
    have hL6 : 16 * (S.L : ℝ) ^ 3 * ((S.L : ℝ) ^ 3 * R) ≤ γ / 2 := by
      have h1 := (le_div_iff₀ (by positivity)).1 (hrc.le.trans hc03)
      rw [hRdef]
      linarith only [h1, n3]
    have key := (hAA S n hSL hn.le hΩ hmT mw RW hmw hsz h126 hC hM hR hD ccube cE cGam cGam' γ β β RX hc0 hc1 hc2 hc3 hc48 hγ hβ le_rfl hβ1 Y hY Wₛ hWs
      U (t • H) 0 0 (p t) ((S.L : ℝ) ^ 3 * b) (2 * (S.L : ℝ) ^ 2 * r) ((S.L : ℝ) ^ 3 * R) hU
      (fun i y => (GaugeGroup.lieCSubmodule hG).smul_mem t (hH i y)) (fun _ _ _ => by simp) o1
      (fun μ x hx => hcube x hx.1.1 (norm_nonneg _) (hJ μ x hx)) (WalkFamilies.FormBoundOn.of_norm o3)
      (WalkFamilies.LocalSizeAt.mono (Set.inter_subset_inter_left _ Set.subset_union_left) hβ.le (localSize_of_p U β (by positivity) (p t) fun x hx μ _ => hpb x hx μ)) n1 (by linarith only [n2, hL4, hc0]) (by linarith only [hL6, hγ])).1
    have hRγ : R < γ := by
      have h1 : R ≤ 16 * (S.L : ℝ) ^ 3 * ((S.L : ℝ) ^ 3 * R) := by
        have h2 : (1 : ℝ) ≤ (S.L : ℝ) ^ 3 := one_le_pow₀ hL1
        have h3 : R ≤ (S.L : ℝ) ^ 3 * R := le_mul_of_one_le_left hR0 h2
        have h4 : (S.L : ℝ) ^ 3 * R ≤ (S.L : ℝ) ^ 3 * ((S.L : ℝ) ^ 3 * R) := le_mul_of_one_le_left (hR0.trans h3) h2
        linarith only [h3, h4, hR0]
      linarith only [h1, hL6, hγ]
    exact admissible_of_current (key.mono hXY) hR0 hRγ fun μ x hx hx' => by
      rw [show p t μ x = _ from ite_eq_left (hXi μ x hx hx')]
      exact hcur μ x (hXi μ x hx hx')
  have h0 : AverageHolo.moveC U (PairConcrete.aC S • ((0 : ℂ) • H)) = U := by rw [zero_smul, smul_zero, AverageHolo.moveC_zero]
  have hz : (0 : Mat) ∈ G.lieC := (GaugeGroup.lieCSubmodule hG).zero_mem
  have h1' : AverageHolo.moveC U (PairConcrete.aC S • ((1 : ℂ) • H)) = AverageHolo.moveC U (PairConcrete.aC S • H) := by rw [one_smul]
  have e0 : (⟨U, 0, 0, current (PairConcrete.aC S) hG U⟩ : Quad (walkSeq S n mw hmw hC) N).EqOn
      ⟨AverageHolo.moveC U (PairConcrete.aC S • ((0 : ℂ) • H)), 0, 0, p 0⟩ X := ⟨fun x _ => rfl, fun μ x hx hx' => ⟨(congrFun (congrFun h0 μ) x).symm,
    ((ite_eq_left (hXi μ x hx hx')).trans (congrFun (congrFun (congrArg (current (PairConcrete.aC S) hG) h0) μ) x)).symm⟩, fun μ ν x _ _ _ _ => rfl⟩
  have e1 : ∀ μ x, x ∈ X → x + unit _ μ ∈ X → AverageHolo.moveC U (PairConcrete.aC S • ((1 : ℂ) • H)) μ x = AverageHolo.moveC U (PairConcrete.aC S • H) μ x ∧
      p 1 μ x = current (PairConcrete.aC S) hG (AverageHolo.moveC U (PairConcrete.aC S • H)) μ x := fun μ x hx hx' => ⟨congrFun (congrFun h1' μ) x,
    (ite_eq_left (hXi μ x hx hx')).trans (congrFun (congrFun (congrArg (current (PairConcrete.aC S) hG) h1') μ) x)⟩
  exact ⟨GridMaps.admissible_of_eqOn hloc
      (Φ := (⟨AverageHolo.moveC U (PairConcrete.aC S • ((1 : ℂ) • H)), 0, 0, p 1⟩ : Quad (walkSeq S n mw hmw hC) N)) ⟨fun x _ => rfl, e1, fun μ ν x _ _ _ _ => rfl⟩ (hadm 1 (by rwa [norm_one])),
    walkMove_of_curve hG (T := walkSeq S n mw hmw hC) U (fun t => t • H) (fun _ => 0) (fun _ => 0) p hT
      (fun t μ x => (GaugeGroup.lieCSubmodule hG).smul_mem t (hH μ x)) (fun _ _ _ _ => hz) (fun _ _ => hz) hp h1 (fun _ => analyticAt_const)
      (fun _ => analyticAt_const) hpa hadm e0 ⟨fun x _ => rfl, fun μ x hx hx' => ⟨(e1 μ x hx hx').1.symm, (e1 μ x hx hx').2.symm⟩, fun μ ν x _ _ _ _ => rfl⟩⟩

end CoreLean.WalkFamilies

end
