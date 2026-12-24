module

public import CoreLean.DA2
public import CoreLean.LAPotTransport
public import CoreLean.LAPairPush

@[expose] public section

/-! # The moved pair under a grid map

BALABAN_CORE.tex, proof of `prop:localised-action`(ii), the grid maps. The constituents of the first kind are derivatives
of the old terms at the pairs moved by forms, `q ↦ (e^{iaA}𝐔, 𝐉 + D^*_𝐔D_𝐔A + F_cur(𝐔, A))` (`movedPair`, `movedSecond`
with `ψ' = 0`). The second entry is local: `D^*_𝐔D_𝐔A` reads the configuration and the form within distance `2`
(`Ds2D1_agree`, from `D1_agree` and `val_agree`), and `F_cur(𝐔, A) = J(e^{iaA}𝐔) − J(𝐔) − D^*_𝐔D_𝐔A` within distance
`4` (`current_agree`). So for a pair on `X` with the fine sites of `X` in `X̂` and forms agreeing at the corresponding
sites of the boxes of the radius `4` about them, the moved pair of the transported pair is the transported moved pair
(`movedPair_push`).
* `Ds2D1_agree`, `movedSecond_agree`, `movedPair_push`. -/

open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies WalkBridge PartitionUnity WalkLocal SequenceOperators SequenceIndex
  BlockFormDirichlet.LayerBump LatticePaths RetainedSmallField RetainedVariational

variable {N : ℕ} [NeZero N]

/-- **`D^*_𝐔D_𝐔A` at matching sites** reads the configuration and the form within distance `2`. -/
lemma Ds2D1_agree (a : ℂ) {n n' : ℕ} [NeZero n] [NeZero n'] {U : Config N n} {U' : Config N n'} {y : Site n}
    {y' : Site n'} (h : AgreeOn U U' y y' 2) {A : Form1 N n} {A' : Form1 N n'} (hA : FAgree A A' y y' 2) (μ : Fin 4) :
    Ds2 a U' (D1 a U' A') μ y' = Ds2 a U (D1 a U A) μ y := by
  unfold Ds2
  refine Finset.sum_congr rfl fun ν _ => ?_
  split_ifs
  · unfold Dbw
    have hv := val_agree h 0 (fun i => by simp) ν false
    rw [ofs_zero, ofs_zero] at hv
    have hw : ∀ i, |(Pi.single ν (-1 : ℤ) : Fin 4 → ℤ) i| + 1 ≤ 2 := fun i => by
      have := abs_single_le_one ν i (c := -1) (by simp); omega
    rw [hv, sub_unit_eq_ofs, sub_unit_eq_ofs, D1_agree a (h.shift _ 1 hw) (hA.shift _ 1 hw) ν μ,
      D1_agree a (h.mono (by norm_num)) (hA.mono (by norm_num)) ν μ]
  · rfl

/-- **`D^*_𝐔D_𝐔A` at sites matching along `σ`.** -/
lemma Ds2D1_agreeP (a : ℂ) {σ : Equiv.Perm (Fin 4)} {n n' : ℕ} [NeZero n] [NeZero n'] {U : Config N n}
    {U' : Config N n'} {y : Site n} {y' : Site n'} (h : AgreeP σ U U' y y' 2) {A : Form1 N n} {A' : Form1 N n'}
    (hA : FAgreeP σ A A' y y' 2) (μ : Fin 4) :
    Ds2 a U' (D1 a U' A') (σ μ) y' = Ds2 a U (D1 a U A) μ y :=
  (Ds2D1_agree a h.toOn hA.toOn (σ μ)).trans
    (Ds2_dirP a σ U (D1 a U A) _ (fun μ ν x => D1_dirP a σ U A μ ν x) μ y)

/-- **The second entry of the moved pair at matching sites** (with `ψ' = 0`). -/
lemma movedSecond_agree {G : GaugeGroup N} (hG : G.LieInput) {σ : Equiv.Perm (Fin 4)} {S S' : SeqDom} (haS : PairConcrete.aC S' = PairConcrete.aC S)
    {U : Config N (SequenceAverages.N0 S)} {U' : Config N (SequenceAverages.N0 S')} {y : Site (SequenceAverages.N0 S)}
    {y' : Site (SequenceAverages.N0 S')} (h : AgreeP σ U U' y y' 4) {A : Form1 N (SequenceAverages.N0 S)}
    {A' : Form1 N (SequenceAverages.N0 S')} (hA : FAgreeP σ A A' y y' 4)
    (hE : AgreeP σ (expMul (PairConcrete.aC S) A U) (expMul (PairConcrete.aC S') A' U') y y' 4)
    {J : Form1 N (SequenceAverages.N0 S)} {J' : Form1 N (SequenceAverages.N0 S')} (μ : Fin 4) (hJ : J' (σ μ) y' = J μ y) :
    movedSecond S' hG U' J' A' 0 (σ μ) y' = movedSecond S hG U J A 0 μ y := by
  unfold movedSecond Fcur
  simp only [D0, Dfw, Pi.zero_apply, Ad, mul_zero, zero_mul, sub_zero, smul_zero, add_zero]
  rw [haS] at hE ⊢
  rw [hJ, Ds2D1_agreeP _ (h.mono (by norm_num)) (hA.mono (by norm_num)) μ, current_agreeP hG _ hE μ,
    current_agreeP hG _ h μ]

namespace WGrid

variable {G : WGrid}

/-- **The moved pair of the transported pair is the transported moved pair** (see the module documentation). -/
theorem movedPair_push {GG : GaugeGroup N} (hG : GG.LieInput) {X : Set (Tor (ellT G.T.L G.T.mT))}
    {X' : Set (Tor (ellT G.T'.L G.T'.mT))} (hXX : fineSet G.T X ⊆ G.X) (hXX' : G.τ.map '' fineSet G.T X = fineSet G.T' X')
    (q : PairOn (N := N) G.T X) (A : Form1 N (SequenceAverages.N0 G.T)) (A' : Form1 N (SequenceAverages.N0 G.T'))
    (hbox : ∀ x ∈ fineSet G.T X, ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ 4) →
      ofs x w ∈ G.X ∧ ∀ μ, A' (G.τ.σ μ) (G.τ.map (ofs x w)) = A μ (ofs x w)) :
    movedPair G.T' hG (pairPush hXX hXX' q) A' 0 = pairPush hXX hXX' (movedPair G.T hG q A 0) := by
  -- the agreements on the boxes of the radius `4` about the sites of `𝐞⁻¹X`
  have hU : ∀ x ∈ fineSet G.T X,
      AgreeP G.τ.σ (pairConfig G.T q) (pairConfig G.T' (pairPush hXX hXX' q)) x (G.τ.map x) 4 :=
    fun x hx w hw μ => by
      rw [← G.map_ofs4 (hXX hx) hw (hbox x hx w hw).1]
      exact pairConfig_push hXX hXX' q (hbox x hx w hw).1 μ
  have hAf : ∀ x ∈ fineSet G.T X, FAgreeP G.τ.σ A A' x (G.τ.map x) 4 := fun x hx v hv ρ => by
    rw [← G.map_ofs4 (hXX hx) hv (hbox x hx v hv).1]
    exact (hbox x hx v hv).2 ρ
  have hE : ∀ x ∈ fineSet G.T X, AgreeP G.τ.σ (expMul (PairConcrete.aC G.T) A (pairConfig G.T q))
      (expMul (PairConcrete.aC G.T') A' (pairConfig G.T' (pairPush hXX hXX' q))) x (G.τ.map x) 4 :=
    fun x hx w hw μ => by
      rw [← G.map_ofs4 (hXX hx) hw (hbox x hx w hw).1]
      show expU ((Complex.I * PairConcrete.aC G.T') • A' (G.τ.σ μ) (G.τ.map (ofs x w))) *
          pairConfig G.T' (pairPush hXX hXX' q) (G.τ.σ μ) (G.τ.map (ofs x w)) =
        expU ((Complex.I * PairConcrete.aC G.T) • A μ (ofs x w)) * pairConfig G.T q μ (ofs x w)
      rw [(hbox x hx w hw).2 μ, pairConfig_push hXX hXX' q (hbox x hx w hw).1 μ, G.aC_eq]
  -- the bonds of `𝐞⁻¹X'` are the images of those of `𝐞⁻¹X`
  have hpre : ∀ (μ : Fin 4) (y : Site (SequenceAverages.N0 G.T')), y ∈ bondsOf (fineSet G.T' X') (G.τ.σ μ) →
      ∃ x, x ∈ bondsOf (fineSet G.T X) μ ∧ G.τ.map x = y := fun μ y hy => by
    rw [← hXX'] at hy
    obtain ⟨x, hx, rfl⟩ := hy.1
    exact ⟨x, (supportBond_map_iff hXX (hXX hx) μ).1 hy, rfl⟩
  refine Prod.ext ?_ ?_
  · funext b'
    obtain ⟨⟨μ, y⟩, hy⟩ := b'
    obtain ⟨μ, rfl⟩ := G.τ.σ.surjective μ
    obtain ⟨x, hxb, rfl⟩ := hpre μ y hy
    have hv := G.scv_pushTo hXX hXX' (movedPair G.T hG q A 0).1 μ x hxb
    have hb' : (G.τ.σ μ, G.τ.map x) ∈ supportBondSet G.T' (fineSet G.T' X') := hy
    have hb : (μ, x) ∈ supportBondSet G.T (fineSet G.T X) := hxb
    unfold supportedConfigValue at hv
    rw [dif_pos hb', dif_pos hb] at hv
    show restrictSupport G.T' (fineSet G.T' X') (MovedPlaquette.move (pairConfig G.T' (pairPush hXX hXX' q)) A'
      (SequenceAverages.a0 G.T')) ⟨(G.τ.σ μ, G.τ.map x), hy⟩ =
      G.pushTo hXX hXX' (movedPair G.T hG q A 0).1 ⟨(G.τ.σ μ, G.τ.map x), hb'⟩
    rw [hv]
    show MovedPlaquette.move (pairConfig G.T' (pairPush hXX hXX' q)) A' (SequenceAverages.a0 G.T') (G.τ.σ μ) (G.τ.map x) =
      MovedPlaquette.move (pairConfig G.T q) A (SequenceAverages.a0 G.T) μ x
    rw [DirectAction.move_eq_expMul, DirectAction.move_eq_expMul, a0_eq_real]
    have he := hE x hxb.1 0 (fun i => by simp) μ
    rw [show (0 : Fin 4 → ℤ) ∘ G.τ.σ.symm = 0 from rfl, ofs_zero, ofs_zero] at he
    rw [G.aC_eq] at he
    exact he
  · funext b'
    obtain ⟨⟨μ, y⟩, hy⟩ := b'
    obtain ⟨μ, rfl⟩ := G.τ.σ.surjective μ
    obtain ⟨x, hxb, rfl⟩ := hpre μ y hy
    have hxX := hXX hxb.1
    show movedSecond G.T' hG (pairConfig G.T' (pairPush hXX hXX' q)) (formValue G.T' X' (pairPush hXX hXX' q).2) A' 0
        (G.τ.σ μ) (G.τ.map x) =
      G.τ.transportF1 (fineSet G.T X) (formValue G.T X (movedPair G.T hG q A 0).2) (G.τ.σ μ) (G.τ.map x)
    rw [transportF1_apply_map hxX hxb.1]
    have hb : (μ, x) ∈ supportBondSet G.T (fineSet G.T X) := hxb
    unfold formValue
    rw [dif_pos hb]
    show _ = movedSecond G.T hG (pairConfig G.T q) (formValue G.T X q.2) A 0 μ x
    exact movedSecond_agree hG G.aC_eq (hU x hxb.1) (hAf x hxb.1) (hE x hxb.1) μ
      (formValue_push hXX hXX' q hxX μ)

end WGrid
end GridMaps
end CoreLean
