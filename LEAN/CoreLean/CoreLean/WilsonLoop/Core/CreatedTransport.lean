module

public import CoreLean.WilsonLoop.Core.CreatedPotGrid

@[expose] public section

/-!
# The new terms `𝐑^{(n+1)}` under the isometries of the grid

`cor:step-r-invariance`(ii) (Core, `BALABAN_CORE.tex`): for two steps with a grid map `τ` which carries the potentials `𝐕` and the terms of the operation,
`𝐑'^{(n+1)}(τ(Z), τ_*q) = 𝐑^{(n+1)}(Z, q)`, for the translations at all the pairs of the domain, and for the maps with permuted directions at the real pairs.

* `StepMap.WalkGood`: the averages of the pair in the regions of the walks do not depend on the first path.
* `StepMap.val_map`: the values along the families of representatives.
* `StepMap.innerPair_push`, `StepMap.createdR_map`: the new term as a function of the pair.
-/

open Set
open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages
  RetainedGauge RetainedUnit SequenceOperators CompressedInverse ConcretePairing RetainedSmallField LatticePaths
  ActStep Contracted Contracted.Grid RetainedVariational GridMaps BlockFormDirichlet.LayerBump RelativeAverage

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L} {ν : SettingNumbers}
  {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ} {ρ : RefNumbers} {α₀ α₁ E₀ : ℝ} {𝔫 : FluctNums}
  {𝒢 𝒢' : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM} {𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀}
  {𝒞' : StepCouplings ρ 𝒢' α₀ α₁ E₀} {X : FluctStep 𝔫 𝒢 𝒞} {X' : FluctStep 𝔫 𝒢' 𝒞'}
  {𝒱 : LAPots 𝔫 hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM ρ α₀ α₁ E₀}
  {W : Finset (scaleGrid 𝒢.S (n + 1)).Idx} {F : WalkNums} {γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇ : ℝ}
  {O : StepObjs hG 𝔫.rM F 𝒢.step.lt_k X.hmw X.hC 𝒢.ΩD 𝒢.Q 𝒢.D.U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇}
  {O' : StepObjs hG 𝔫.rM F 𝒢'.step.lt_k X'.hmw X'.hC 𝒢'.ΩD 𝒢'.Q 𝒢'.D.U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇}

section Mono

variable {G : GaugeGroup N} {S : SeqDom} {n : ℕ} {Λ : Finset (scaleGrid S (n + 1)).Idx} {Sb : Set (Bd S n)}
  {Pr : Type*} [NormedAddCommGroup Pr] [NormedSpace ℂ Pr] {𝓛 : Set Pr} {Gm : Type*} {κ E₀ εV εV' t : ℝ}

/-- The data with a larger bound of the potentials. -/
def _root_.CoreLean.WalkFamilies.FluctData.monoV (h0 : 0 < εV) (h : εV ≤ εV') (d : FluctData G S n Λ Sb 𝓛 ℂ Gm κ E₀ εV t) : FluctData G S n Λ Sb 𝓛 ℂ Gm κ E₀ εV' t :=
  { d with
    V_bd := fun Y hY l hl A hA => by
      obtain ⟨Qf, V'', h1, h2, h3⟩ := d.V_bd Y hY l hl A hA
      have h4 : 0 ≤ E₀ := by
        have h5 : 0 ≤ E₀ * (εV * Real.exp (-(4 / 5) * κ * dn Y)) := by rw [← mul_assoc]; exact (norm_nonneg _).trans h3
        exact nonneg_of_mul_nonneg_left h5 (mul_pos h0 (Real.exp_pos _))
      exact ⟨Qf, V'', h1, fun b b' => (h2 b b').trans (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le),
        h3.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h h4) (Real.exp_pos _).le)⟩ }

/-- The function `𝖤(X)` does not depend on the bound of the potentials. -/
theorem _root_.CoreLean.WalkFamilies.ActStep.Em_monoV {hG : G.LieInput} {rM : ℝ} {F : ActNums} {hj : n + 1 ≤ S.k} {mw : ℕ} {hmw : mw ≤ (oldSeq S n).mM}
    {hC : RetainedBaseCells (oldSeq S n) mw} {γ CD : ℝ} {ΩD : Set (Tor (ellT S.L S.mT))} [Fact (S.IsWide ΩD)] (A : ActStep hG rM F hj hmw hC ΩD γ CD)
    (h0 : 0 < εV) (h : εV ≤ εV') (d : FluctData G S n Λ Sb 𝓛 ℂ Gm κ E₀ εV t) (a : Pr → Fd N S n) (q : Quad (walkSeq S n mw hmw hC) N) (l : Pr)
    (X : Finset (scaleGrid S (n + 1)).Idx) : A.Em (d.monoV h0 h) a q l X = A.Em d a q l X :=
  Em_congr_data A (d.monoV h0 h) d rfl rfl (fun _ _ => rfl) (fun _ _ => rfl) rfl q X

end Mono

namespace StepMap

variable (m : StepMap X X' 𝒱 W) {I : X.CreatedInput O} {I' : X'.CreatedInput O'} {Z : Finset (scaleGrid 𝒢.S (n + 1)).Idx} (hZ : Z ⊆ W)

/-- **The averages of the pair in the regions of the walks** of the polymers `Z₁ ⊆ Z` do not depend on the first path. -/
def WalkGood (q : PairOn (N := N) 𝒢.S (X.gs Z)) : Prop :=
  ∀ (Z₁ : Finset (scaleGrid 𝒢.S (n + 1)).Idx) (h : Z₁ ⊆ Z), ∀ x ∈ ((m.D.restr hZ).restr h).W.inn.X,
    SGoodCOn (S := walkSeq 𝒢.S n 𝔫.mw X.hmw X.hC) ((m.D.restr hZ).restr h).W.inn.X (pairConfig 𝒢.S q) x
      ((walkSeq 𝒢.S n 𝔫.mw X.hmw X.hC).toDomSeq.sc x + 1)

/-- **The conditions at a pair**: the directions are fixed, or the pair is real and its averages are good. -/
def GoodAt (q : PairOn (N := N) 𝒢.S (X.gs Z)) : Prop := m.τ.σ = 1 ∨ 𝒢.PairReal q ∧ X.NearGood Z q ∧ m.WalkGood hZ q

/-- **The values of the new terms at corresponding pairs** agree, whatever representatives are chosen. -/
theorem val_map {hGc : IsClosed G.mats} {hP₀ : P₀.Good} (H : GridNums X F γ C₁₉ hGc hP₀) (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ))
    (hh : 1 ≤ hS R₀) (hPG : GridGood G hG hGc hconn (hS R₀) hh P₀) (hI : m.InputCorr I I')
    (hZc : (scaleGrid 𝒢.S (n + 1)).Conn Z) (hZc' : (scaleGrid 𝒢'.S (n + 1)).Conn (m.im Z))
    (hW : ∀ D : StepGrid 𝒢 𝒢' O O' (X.gs Z) (X'.gs (m.im Z)), D.WalksCorr I.cΓ) {m₁ m₂ : ℕ} {D₁ : Set (Fin m₁ → ℂ)} {D₂ : Set (Fin m₂ → ℂ)}
    (f : FluctStep.CreatedFam I Z m₁ D₁) (f' : FluctStep.CreatedFam I' (m.im Z) m₂ D₂) {z : Fin m₁ → ℂ} (hz : z ∈ D₁) {z' : Fin m₂ → ℂ} (hz' : z' ∈ D₂)
    (h : f'.q z' = m.push hZ (f.q z)) (hgood : m.GoodAt hZ (f.q z))
    (hargs : ArgsCarried 𝒞' m.τ (X'.gs (m.im Z)) (f.q z) f.U) :
    f'.val 𝒱 (m.im_sub hZ) hZc' z' = f.val 𝒱 (hZ.trans m.sub) hZc z := by
  have r := f.rep z hz
  have r' := f'.rep z' hz'
  obtain ⟨U₀, A₀, K₀, ψ₀, p₀, r₀, heq, -⟩ := m.exists_rep_push (O := O) (O' := O') hZ H hconn hh hPG f.hBr f.radii r
  have hr₀ := f.radii.other X'
  have e₀ : pt (T := walkSeq 𝒢'.S n 𝔫.mw X'.hmw X'.hC) hG (X'.Ur U₀) (X'.repW (m.push hZ (f.q z)) U₀ A₀ K₀ ψ₀ p₀) =
    X'.repQ (m.push hZ (f.q z)) U₀ K₀ ψ₀ p₀ := X'.pt_repW r₀
  have e₁ : pt (T := walkSeq 𝒢.S n 𝔫.mw X.hmw X.hC) hG (X.Ur f.U) (X.repW (f.q z) f.U (f.A' z) (f.K z) (f.ψ z) (f.p z)) = f.quad z := X.pt_repW r
  have e₂ : pt (T := walkSeq 𝒢'.S n 𝔫.mw X'.hmw X'.hC) hG (X'.Ur f'.U) (f'.coord z') = f'.quad z' := f'.pt_coord hz'
  have hs : X'.A.SamePair (m.im Z) (X'.repQ (m.push hZ (f.q z)) U₀ K₀ ψ₀ p₀) (f'.quad z') := by
    rw [h] at r'
    have e : f'.quad z' = X'.repQ (m.push hZ (f.q z)) f'.U (f'.K z') (f'.ψ z') (f'.p z') := by unfold FluctStep.RepFam.quad; rw [h]
    rw [e]; exact X'.samePair_rep (m.im_sub hZ) hr₀ f'.radii r₀ r'
  have hadmq : Admissible X.A.hD 𝔫.F.RW (𝔫.F.dom G 𝔫.γ (T := walkSeq 𝒢.S n 𝔫.mw X.hmw X.hC) n (hM := X.A.hM) (hR := X.A.hR)) (X.A.Zm Z) (f.quad z) :=
    (X.adm_rep (hZ.trans m.sub) f.radii r).1
  -- the comparison of the functions `𝖤(Z)` for two data with the cut-offs of the steps
  have key : ∀ {ε ε' t' : ℝ} (d : FluctData G 𝒢.S n X.ΛF 𝒢.bs D₁ ℂ PEmpty.{1} κ E₀ ε (5 / 3 * I.t))
      (d' : FluctData G 𝒢'.S n X'.ΛF 𝒢'.bs D₂ ℂ PEmpty.{1} κ E₀ ε' t'), 0 < ε' → 2 * ε' * ((𝒢'.S.L : ℝ) ^ 𝒢'.S.mM) ^ (8 : ℕ) ≤ 𝔫.cA → t' = 5 / 3 * I.t →
      ActCond 𝔫.F 𝒢.S 𝔫.cA 𝔫.CA κ ε (5 / 3 * I.t) → (∀ b M, d.χ b M = X.cut.χ b (𝒞.g * ‖M‖)) → (∀ b M, d'.χ b M = X'.cut.χ b (𝒞'.g * ‖M‖)) →
      (∀ Y, (scaleGrid 𝒢.S n).Conn Y → coarseSet 𝒢.S 𝒢.step.lt_k Y ⊆ Z → ∀ A ∈ SmallFd G (S₀ 𝒢.S n 𝒢.bs Y) (5 / 3 * I.t),
        ∀ A' ∈ SmallFd G (S₀ 𝒢'.S n 𝒢'.bs (Y.image (m.D.φ n))) (5 / 3 * I.t), (∀ b b', (m.D.restr hZ).BRel b b' → A' b'.1 b'.2 = A b.1 b.2) →
          d'.V (Y.image (m.D.φ n)) z' A' = d.V Y z A) →
      X'.A.Em d' (fun _ => 0) (pt (T := walkSeq 𝒢'.S n 𝔫.mw X'.hmw X'.hC) hG (X'.Ur f'.U) (f'.coord z')) z' (m.im Z) =
        X.A.Em d (fun _ => 0) (pt (T := walkSeq 𝒢.S n 𝔫.mw X.hmw X.hC) hG (X.Ur f.U) (f.coord z)) z Z := by
    intro ε ε' t' d d' hε0 hεA ht hcond hχd hχd' hV
    -- the bounds of the potentials of the two steps need not agree: both data satisfy the larger one
    have hε1 := hcond.εV0
    have hεA : 2 * max ε ε' * ((𝒢.S.L : ℝ) ^ 𝒢.S.mM) ^ (8 : ℕ) ≤ 𝔫.cA := by
      rcases max_choice ε ε' with h1 | h1
      · rw [h1]; exact hcond.εA
      · rw [h1, ← StepGrid.L_same 𝒢 𝒢', ← StepGrid.mM_same 𝒢 𝒢']; exact hεA
    replace hcond : ActCond 𝔫.F 𝒢.S 𝔫.cA 𝔫.CA κ (max ε ε') (5 / 3 * I.t) :=
      ⟨hcond.L49, hcond.κ10, hcond.κM, hcond.exp, hcond.εV0.trans_le (le_max_left _ _), hcond.t0, hεA⟩
    rw [e₂, ← X.A.Em_monoV hε1 (le_max_left ε ε') d, ← X'.A.Em_monoV hε0 (le_max_right ε ε') d']
    refine (m.D.restr hZ).Em_zero_rep X.bs_eq X'.bs_eq X'.hRX X.lieC X.inner.sub X'.inner.sub (m.gs_sub hZ) (m.gs_sub' hZ) (hZ.trans m.sub) (m.im_sub hZ)
      (d.monoV hε1 (le_max_left ε ε')) (d'.monoV hε0 (le_max_right ε ε')) rfl ht hcond.t0 (fun b b' hbb hb => ?_) (fun b M _ v hv => ?_) (fun b M _ v hv => ?_) hz hz' hV X.act hcond (X.Ur_mem r.rep.real_mem)
      (X'.Ur_mem r₀.rep.real_mem) (X.adm_repW (hZ.trans m.sub) f.radii r) (X'.adm_repW (m.im_sub hZ) hr₀ r₀) ?_ ?_ ?_ ?_
    · obtain ⟨e3, e4⟩ := (m.D.restr hZ).brel_ups hbb
      obtain ⟨x, hx, l1, -⟩ := (m.D.restr hZ).brel_end hbb
      obtain ⟨y, hy, l2, -⟩ := (m.D.restr hZ).brel_end' hbb
      have h4 := m.cut b.1 b.2 b'.2 hb (by rw [l1]; exact gset_mono hZ hx) (by rw [l2]; exact gset_mono hZ hy) e4
      replace h4 : X'.cut.χ (b'.1, b'.2) = X.cut.χ (b.1, b.2) := by rw [e3]; exact h4
      funext M
      change d'.χ b' M = d.χ b M
      rw [hχd, hχd', m.g_eq]
      exact congrFun h4 _
    · change d.χ b (Ad v M) = d.χ b M
      rw [hχd, hχd, SmallPlaquettes.norm_Ad_unitary G hv]
    · change d'.χ b (Ad v M) = d'.χ b M
      rw [hχd', hχd', SmallPlaquettes.norm_Ad_unitary G hv]
    · rw [e₀, e₁]; exact heq
    · rw [e₁]; exact hgood.imp_right fun h2 Z₁ hZ₁ x hx => h2.2.2 Z₁ hZ₁ x hx
    · rw [e₁]; exact hadmq
    · rw [e₀]; exact hs
  -- the potentials of the localised action
  have hV : ∀ Y, (scaleGrid 𝒢.S n).Conn Y → coarseSet 𝒢.S 𝒢.step.lt_k Y ⊆ Z → ∀ A ∈ SmallFd G (S₀ 𝒢.S n 𝒢.bs Y) (5 / 3 * I.t),
      ∀ A' ∈ SmallFd G (S₀ 𝒢'.S n 𝒢'.bs (Y.image (m.D.φ n))) (5 / 3 * I.t), (∀ b b', (m.D.restr hZ).BRel b b' → A' b'.1 b'.2 = A b.1 b.2) →
        (f'.dat 𝒱 (m.im_sub hZ) hZc').V (Y.image (m.D.φ n)) z' A' = (f.dat 𝒱 (hZ.trans m.sub) hZc).V Y z A := fun Y hY hYZ A hA A' hA' hAA => by
    have hYs : Y ⊆ fineSet 𝒢.step.lt_k Z := subset_fineSet 𝒢.step.lt_k hYZ
    have hYi : 𝒢.YIn (gset 𝒢.S n Y) (X.gs Z) := FluctStep.yIn_of_covers (X := X) hY (Finset.Subset.refl _) hYZ
    have hYZ' : coarseSet 𝒢'.S 𝒢'.step.lt_k (Y.image (m.D.φ n)) ⊆ m.im Z := (m.im_coarse hZ hYZ).subset.trans (Finset.image_subset_image hYZ)
    have hYi' : 𝒢'.YIn (gset 𝒢'.S n (Y.image (m.D.φ n))) (X'.gs (m.im Z)) :=
      FluctStep.yIn_of_covers (X := X') (((m.D.restr hZ).isoN.conn_iff hYs).2 hY) (Finset.Subset.refl _) hYZ'
    have h1 : gset 𝒢.S n Y ⊆ X.gs Z := Set.subset_union_left.trans hYi.2
    have h2 : gset 𝒢'.S n (Y.image (m.D.φ n)) ⊆ X'.gs (m.im Z) := Set.subset_union_left.trans hYi'.2
    have hAr : 𝒢.IsRealField 𝒞.g 𝔫.εf A := isRealField_of_small 𝒞.g_pos X.εf_pos subset_rfl (I.t_eq ▸ hA)
    have hAr' : 𝒢'.IsRealField 𝒞'.g 𝔫.εf A' := isRealField_of_small 𝒞'.g_pos X.εf_pos subset_rfl (by rw [m.g_eq, ← I.t_eq]; exact hA')
    rw [FluctStep.CreatedFam.dat_V, FluctStep.CreatedFam.dat_V, h]
    unfold FluctStep.Wp
    rw [ite_eq_left hYi, ite_eq_left hYi']
    exact m.pots f.Br f.hBr f.le_Br f.a₀ f.a₁ f.radii Z hZc hZ (X'.gs (m.im Z)) (X'.zcond (m.im_sub hZ) hZc') (m.D.restr hZ).image_gfine _ _ hYi hYi'
      (m.maps_fine hZ hYs h1 h2) (f.q z) f.U (f.A' z) (f.K z) (f.ψ z) (f.p z) r (f.args z hz) (m.push hZ (f.q z)) (m.push_corr hZ (f.q z))
      (fun U' hU => hargs _ U' (m.push_corr hZ (f.q z)) hU) (hgood.imp_right (·.1)) A A' hAr hAr' (m.fieldCorr hZ hYZ hYZ' h1 hA hA' hAA)
  have hgood' : m.τ.σ = 1 ∨ 𝒢.PairReal (f.q z) ∧ X.NearGood Z (f.q z) := hgood.imp_right fun h1 => ⟨h1.1, h1.2.1⟩
  have ht' : 5 / 3 * I'.t = 5 / 3 * I.t := by rw [hI.t]
  unfold FluctStep.CreatedFam.val WilsonLoop.createdTerm
  refine congrArg₂ (· - ·) (key _ _ I'.cond.εV0 I'.cond.εA ht' ⟨I.cond.L49, I.cond.κ10, I.cond.κM, I.cond.exp, I.cond.εV0, mul_pos (by norm_num) I.t_pos, I.cond.εA⟩
    (fun b M => f.dat_χ 𝒱 _ hZc b M) (fun b M => f'.dat_χ 𝒱 _ hZc' b M) fun Y hY hYZ A hA A' hA' hAA => ?_)
    (key _ _ X'.cond.1.εV0 X'.cond.1.εA ht' (by rw [I.t_eq]; exact X.cond.1)
      (fun b M => f.dat_χ 𝒱 _ hZc b M) (fun b M => f'.dat_χ 𝒱 _ hZc' b M) hV)
  exact congrArg₂ (fun a b : ℂ => a + 1 * b) (hV Y hY hYZ A hA A' hA' hAA)
    (m.createdPot_map hZ H hconn hh hPG hI hZc hW f f' hz hz' h hgood' hY hYZ hA hA' hAA)

/-- **The transport of the pair with the second entry `0` at the bonds which are not interior.** -/
theorem innerPair_push (q : PairOn (N := N) 𝒢.S (X.gs Z)) : innerPair (m.push hZ q) = m.push hZ (innerPair q) := by
  have hN := (m.D.restr hZ).W.eight_lt_N0
  have hN7 : 7 ≤ SequenceAverages.N0 𝒢.S := by
    have h1 : (2 * 4 : ℤ) < (SequenceAverages.N0 𝒢.S : ℤ) := hN.1
    omega
  have hN7' : 7 ≤ SequenceAverages.N0 𝒢'.S := by
    have h1 : (2 * 4 : ℤ) < (SequenceAverages.N0 𝒢'.S : ℤ) := hN.2
    omega
  have him : (m.D.restr hZ).τ.map '' gfine 𝒢.S (n + 1) Z = gfine 𝒢'.S (n + 1) (m.im Z) := (m.D.restr hZ).image_gfine
  refine m.eq_push hZ fun μ x hb hb' => ?_
  obtain ⟨h1, h2⟩ := m.push_corr hZ q μ x hb hb'
  refine ⟨h1, ?_⟩
  have h3 := interior_mapW_iff (m.D.restr hZ).τ hN7 hN7' (W := gfine 𝒢.S (n + 1) Z) Set.Subset.rfl hb.1 μ
  rw [him] at h3
  exact if_congr h3 h2 rfl

/-- **`cor:step-r-invariance`(ii)**: the new terms at a pair of the domain and at its transport agree, if the transport lies in the domain. -/
theorem createdR_map {hGc : IsClosed G.mats} {hP₀ : P₀.Good} (H : GridNums X F γ C₁₉ hGc hP₀) (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ))
    (hh : 1 ≤ hS R₀) (hPG : GridGood G hG hGc hconn (hS R₀) hh P₀) (hI : m.InputCorr I I')
    (hZc : (scaleGrid 𝒢.S (n + 1)).Conn Z) (hZc' : (scaleGrid 𝒢'.S (n + 1)).Conn (m.im Z))
    (hW : ∀ D : StepGrid 𝒢 𝒢' O O' (X.gs Z) (X'.gs (m.im Z)), D.WalksCorr I.cΓ) {q : PairOn (N := N) 𝒢.S (X.gs Z)} (hq : q ∈ FluctStep.createdDom I Z)
    (hq' : m.push hZ q ∈ FluctStep.createdDom I' (m.im Z)) (hgood : m.GoodAt hZ (innerPair q))
    (hargs : ∀ U, PairArgs 𝒢.OD 𝒞.T (X.gs Z) (innerPair q) U → ArgsCarried 𝒞' m.τ (X'.gs (m.im Z)) (innerPair q) U) :
    FluctStep.createdR 𝒱 I' (m.im_sub hZ) hZc' (m.push hZ q) = FluctStep.createdR 𝒱 I (hZ.trans m.sub) hZc q := by
  obtain ⟨c⟩ := id hq
  obtain ⟨c'⟩ := id hq'
  rw [FluctStep.createdR_eq 𝒱 (hZ.trans m.sub) hZc hq c.f c.mem c.at_eq, FluctStep.createdR_eq 𝒱 (m.im_sub hZ) hZc' hq' c'.f c'.mem c'.at_eq]
  exact m.val_map hZ H hconn hh hPG hI hZc hZc' hW c.f c'.f c.mem c'.mem (by rw [c'.at_eq, c.at_eq]; exact m.innerPair_push hZ q)
    (by rw [c.at_eq]; exact hgood) (by rw [c.at_eq]; exact hargs _ (c.at_eq ▸ c.f.args _ c.mem))

end StepMap

end WalkFamilies
end CoreLean

end
