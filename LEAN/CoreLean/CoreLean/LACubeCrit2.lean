module

public import CoreLean.GridDG25
public import CoreLean.LACubeRowsJ
public import CoreLean.LACubeCrit

@[expose] public section

/-! # Criticality on a support under a grid map

BALABAN_CORE.tex, proof of `prop:localised-action`(ii), the grid maps: the hypothesis of the uniqueness clause of
`thm:critical`(ii) that the move of the transported comparison solution is critical on the transported support. The
settings are the reblocked minimal sequences of `G.T` and `G.T'`, the support of the first is `W = ef⁻¹(Ω_D)` with
`W ⊆ X`, that of the second is `τ(W)`.

Criticality on `W` (`SupportedCriticalField`) asks that the current `J_W(U)` of the plaquettes of `W` pair to zero with
every real form of the bonds of `W` whose rows `Q(U)A` vanish on the retained bonds of `W`. Given a test form `A'` of
the second setting, its pull-back `A = A' ∘ τ` on the bonds of `W` (`pullBonds`) is a test form of the first: it agrees
with `A'` on the boxes about corresponding sites (`pullBonds_agree`), so its rows at a retained bond `c` are those of
`A'` at `τ(c)` (`Qseq_minimal_cfg`, the configurations agreeing on the boxes by `supported_agree'`), and these vanish.
The two pairings are sums over corresponding bonds of the supports with equal terms (`supportCurrent_map`).
* `Qseq_minimal_cfg`, `pullBonds`, `pullBonds_agree`, `supportedCritical_push`, `critical_transport`. -/

open Set
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies SequenceAverages LatticePaths RetainedSmallField SequenceIndex RetainedGauge
  RetainedUnit MultiscaleAverages RetainedVariational RelativeAverage WalkLocal PairConcrete
  BlockFormDirichlet.LayerBump SequenceOperators AverageHolo ConcretePairing

variable {N : ℕ}

namespace WGrid

variable (G : WGrid) {m₁ mc m : ℕ} (hm : m ≤ G.T.k) (hm' : m ≤ G.T'.k) (hmc : mc ≤ G.T.mT)
  (hmc' : mc ≤ G.T'.mT) (Z : Set (Tor (ellT G.T.L G.T.mT))) (Z' : Set (Tor (ellT G.T'.L G.T'.mT)))
  (hΩ : ∀ i, 1 ≤ i → i ≤ m → G.T'.ef ⁻¹' minimalDomain G.T' m₁ mc Z' i =
      G.τ.map '' (G.T.ef ⁻¹' minimalDomain G.T m₁ mc Z i))
  (hΩX : ∀ i, 1 ≤ i → i ≤ m → G.T.ef ⁻¹' minimalDomain G.T m₁ mc Z i ⊆ G.X)
  (hmM : m ≤ G.T.mM + G.n + 1) (hsm : 2 * G.S.L ^ m < SequenceAverages.N0 G.T)
  (hsm' : 2 * G.S.L ^ m < SequenceAverages.N0 G.T') (hm₁ : m₁ ≤ mc)

local notation "M" => minimalSeq G.T m₁ mc Z m hm hmc
local notation "M'" => minimalSeq G.T' m₁ mc Z' m hm' hmc'
local notation "RT" => retainedBaseReblock (M) m₁ hm₁ (retained_base_cells hm₁)
local notation "RT'" => retainedBaseReblock (M') m₁ hm₁ (retained_base_cells hm₁)

/-- **The rows at corresponding bonds agree for configurations agreeing about the initial sites**: `Qseq_minimal` for
any configurations `U`, `U'` agreeing on the box of the radius `radL_{j}(0)` about the initial site of the bond. -/
theorem Qseq_minimal_cfg [NeZero N]
    (c : LBond (M)) (hc : initialFine (M) c ∈ G.X)
    (hend : ofs (initialFine (M) c) (Pi.single c.1.2.2 ((G.S.L ^ c.1.1 : ℕ) : ℤ)) ∈ G.X)
    (hNbig : ∀ j < c.1.1, 2 * ((7 * SequenceAverages.hS (M) + 2 : ℕ) : ℤ) <
      (MultiscaleAverages.nn (SequenceAverages.hS (M)) (M).mT (M).k j : ℤ))
    (hNbig' : ∀ j < c.1.1, 2 * ((7 * SequenceAverages.hS (M) + 2 : ℕ) : ℤ) <
      (MultiscaleAverages.nn (SequenceAverages.hS (M')) (M').mT (M').k j : ℤ))
    (U : Config N (SequenceAverages.N0 G.T)) (U' : Config N (SequenceAverages.N0 G.T'))
    (hU : AgreeP G.τ.σ U U' (initialFine (M) c) (G.τ.map (initialFine (M) c)) (radL (SequenceAverages.hS G.T) c.1.1 0))
    (A : Form1 N (SequenceAverages.N0 G.T)) (A' : Form1 N (SequenceAverages.N0 G.T'))
    (hA : ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ (radL (SequenceAverages.hS G.T) c.1.1 0 : ℤ)) → ∀ μ,
      A' (G.τ.σ μ) (ofs (G.τ.map (initialFine (M) c)) (v ∘ G.τ.σ.symm)) = A μ (ofs (initialFine (M) c) v))
    -- for permuted directions the averages of `U` do not depend on the first path
    (hg : G.τ.σ = 1 ∨ ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ (radL (SequenceAverages.hS G.T) c.1.1 0 : ℤ)) →
      LevGood (SequenceAverages.hS (M)) (M).mT (M).k U (ofs (initialFine (M) c) v) c.1.1) :
    SequenceAverages.Qseq (M') (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U' A' (G.minLbMap hm hm' hmc hmc' Z Z' hΩ hΩX hmM hsm hsm' c hc hend) =
      SequenceAverages.Qseq (M) (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U A c := by
  have hkT : c.1.1 ≤ (M).k := c.property.1
  have hkT' : c.1.1 ≤ (M').k := by
    have h : c.1.1 ≤ G.T.k := hkT
    show c.1.1 ≤ G.T'.k
    rw [show G.T'.k = G.T.k from G.hk]; exact h
  have hlat : Blocks.InLat (M).L c.1.1 (initialFine (M) c) := initialFine_inLat (M) c
  have hlat' : Blocks.InLat (M').L c.1.1 (G.τ.map (initialFine (M) c)) := by
    rw [← G.initialFine_minLbMap hm hm' hmc hmc' Z Z' hΩ hΩX hmM hsm hsm' c hc hend]
    exact initialFine_inLat (M') _
  have e1 : upN (SequenceAverages.hS (M)) G.T.mT G.T.k c.1.1
      (SequenceAverages.crd (M) c.1.1 ((M).ef (initialFine (M) c))) = initialFine (M) c :=
    upN_crd (M) c.1.1 hkT _ hlat
  have e2 : upN (SequenceAverages.hS (M')) G.T'.mT G.T'.k c.1.1
      (SequenceAverages.crd (M') c.1.1 ((M').ef (G.τ.map (initialFine (M) c)))) = G.τ.map (initialFine (M) c) :=
    upN_crd (M') c.1.1 hkT' _ hlat'
  have hc1 : c.1.2.1 = (M).ef (initialFine (M) c) := (ef_initialFine (M) c).symm
  show MultiscaleAverages.Qcomp (SequenceAverages.hS (M')) G.T'.mT G.T'.k (fun _ => True)
      (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U' c.1.1 A'
      (G.τ.σ c.1.2.2) (SequenceAverages.crd (M') c.1.1 ((M').ef (G.τ.map (initialFine (M) c)))) =
    MultiscaleAverages.Qcomp (SequenceAverages.hS (M)) G.T.mT G.T.k (fun _ => True)
      (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U c.1.1 A
      c.1.2.2 (SequenceAverages.crd (M) c.1.1 c.1.2.1)
  rw [hc1]
  have key := Qcomp_agreeP₂ (σ := G.τ.σ) (SequenceAverages.hS (M)) (SequenceAverages.hS (M')) G.hS_eq U U' A A'
    c.1.1 hNbig hNbig' c.1.1 hkT hkT' le_rfl
    (SequenceAverages.crd (M) c.1.1 ((M).ef (initialFine (M) c)))
    (SequenceAverages.crd (M') c.1.1 ((M').ef (G.τ.map (initialFine (M) c)))) 0 (by rw [e1, e2]; exact hU)
    (fun v hv μ => by rw [e1, e2]; exact hA v hv μ)
    (hg.imp_right fun g v hv => by rw [e1]; exact g v hv) 0 (fun i => by simp) c.1.2.2
  have h1 : SequenceAverages.crd (M') c.1.1 ((M').ef (G.τ.map (initialFine (M) c))) =
      LatticePaths.ofs (SequenceAverages.crd (M') c.1.1 ((M').ef (G.τ.map (initialFine (M) c)))) 0 :=
    (funext (ofs_zero_apply _)).symm
  have h2 : SequenceAverages.crd (M) c.1.1 ((M).ef (initialFine (M) c)) =
      LatticePaths.ofs (SequenceAverages.crd (M) c.1.1 ((M).ef (initialFine (M) c))) 0 :=
    (funext (ofs_zero_apply _)).symm
  rw [h1, h2]
  exact key

/-- **The pull-back of a form of the second setting to the bonds of `W`**: `A'(τ x)` at a bond `x` of `W`, and `0`
elsewhere. -/
def pullBonds (W : Set (Site (SequenceAverages.N0 G.T))) (A' : Form1 N (SequenceAverages.N0 G.T')) :
    Form1 N (SequenceAverages.N0 G.T) :=
  fun μ x => if x ∈ bondsOf W μ then A' (G.τ.σ μ) (G.τ.map x) else 0

/-- **The pull-back agrees with the form about corresponding sites**, for a form vanishing off the bonds of `τ(W)` and
offsets which are small in both tori. -/
lemma pullBonds_agree {W : Set (Site (SequenceAverages.N0 G.T))} (hW : W ⊆ G.X)
    (A' : Form1 N (SequenceAverages.N0 G.T')) (hvan : ∀ μ y, y ∉ bondsOf (G.τ.map '' W) μ → A' μ y = 0)
    {y : Site (SequenceAverages.N0 G.T)} (hy : y ∈ G.X) {v : Fin 4 → ℤ}
    (hv : ∀ i, 2 * (|v i| + 1) < (SequenceAverages.N0 G.T : ℤ))
    (hv' : ∀ i, 2 * (|v i| + 1) < (SequenceAverages.N0 G.T' : ℤ)) (μ : Fin 4) :
    A' (G.τ.σ μ) (ofs (G.τ.map y) (v ∘ G.τ.σ.symm)) = G.pullBonds W A' μ (ofs y v) := by
  have hs : ∀ i, 2 * |v i| < (SequenceAverages.N0 G.T : ℤ) := fun i => by have := hv i; linarith
  have hs' : ∀ i, 2 * |v i| < (SequenceAverages.N0 G.T' : ℤ) := fun i => by have := hv' i; linarith
  have hμ : ∀ i, |((v + Pi.single μ (1 : ℤ) : Fin 4 → ℤ)) i| ≤ |v i| + 1 := fun i => by
    rw [Pi.add_apply]
    refine (abs_add_le _ _).trans ?_
    have := abs_single_le_one μ i (c := 1) (by simp)
    linarith
  have hs1 : ∀ i, 2 * |((v + Pi.single μ (1 : ℤ) : Fin 4 → ℤ)) i| < (SequenceAverages.N0 G.T : ℤ) := fun i => by
    have := hμ i; have := hv i; linarith
  have hs1' : ∀ i, 2 * |((v + Pi.single μ (1 : ℤ) : Fin 4 → ℤ)) i| < (SequenceAverages.N0 G.T' : ℤ) := fun i => by
    have := hμ i; have := hv' i; linarith
  have e : ∀ {K : ℕ} [NeZero K] (z : Site K), ofs z v + CoreLean.unit K μ = ofs z (v + Pi.single μ 1) :=
    fun z => by rw [ofs_add_single, one_smul]
  have e' : ofs (G.τ.map y) (v ∘ G.τ.σ.symm) + CoreLean.unit _ (G.τ.σ μ) =
      ofs (G.τ.map y) ((v + Pi.single μ (1 : ℤ)) ∘ G.τ.σ.symm) := by
    rw [show (v + Pi.single μ (1 : ℤ)) ∘ G.τ.σ.symm = v ∘ G.τ.σ.symm + Pi.single (G.τ.σ μ) 1 from
      congrArg (v ∘ G.τ.σ.symm + ·) (GridMaps.single_comp_symm G.τ.σ μ 1), ofs_add_single, one_smul]
  have hiff : ofs y v ∈ bondsOf W μ ↔ ofs (G.τ.map y) (v ∘ G.τ.σ.symm) ∈ bondsOf (G.τ.map '' W) (G.τ.σ μ) := by
    show (ofs y v ∈ W ∧ ofs y v + CoreLean.unit _ μ ∈ W) ↔
      (ofs (G.τ.map y) (v ∘ G.τ.σ.symm) ∈ G.τ.map '' W ∧
        ofs (G.τ.map y) (v ∘ G.τ.σ.symm) + CoreLean.unit _ (G.τ.σ μ) ∈ G.τ.map '' W)
    rw [e, e', G.τ.ofs_mem_image_iff hW hy hs hs', G.τ.ofs_mem_image_iff hW hy hs1 hs1']
  unfold pullBonds
  split_ifs with h
  · rw [G.τ.map_ofs hy (hW h.1) hs hs']
  · exact hvan _ _ (fun h' => h (hiff.2 h'))

include hΩ hΩX hmM hsm hsm' in
/-- **Criticality on the support is carried by the grid map** (see the module documentation), for supported
configurations agreeing at corresponding bonds of the supports. -/
theorem supportedCritical_push [NeZero N] {Gg : GaugeGroup N} (hG : Gg.LieInput)
    (ΩD : Set (Tor (ellT G.T.L G.T.mT))) (ΩD' : Set (Tor (ellT G.T'.L G.T'.mT)))
    (hWX : G.T.ef ⁻¹' ΩD ⊆ G.X) (hW' : G.τ.map '' (G.T.ef ⁻¹' ΩD) = G.T'.ef ⁻¹' ΩD')
    (hrad : ∀ j ≤ m, 2 * (radL (SequenceAverages.hS G.T) j 0 + 1) < SequenceAverages.N0 G.T ∧
      2 * (radL (SequenceAverages.hS G.T) j 0 + 1) < SequenceAverages.N0 G.T')
    (hNbig : ∀ c : LBond (M), ∀ j < c.1.1, 2 * ((7 * SequenceAverages.hS (M) + 2 : ℕ) : ℤ) <
      (MultiscaleAverages.nn (SequenceAverages.hS (M)) (M).mT (M).k j : ℤ))
    (hNbig' : ∀ c : LBond (M), ∀ j < c.1.1, 2 * ((7 * SequenceAverages.hS (M) + 2 : ℕ) : ℤ) <
      (MultiscaleAverages.nn (SequenceAverages.hS (M')) (M').mT (M').k j : ℤ))
    (U : SupportedConfig (RT) (G.T.ef ⁻¹' ΩD) N) (U' : SupportedConfig (RT') (G.T'.ef ⁻¹' ΩD') N)
    (hUU : ∀ μ x, x ∈ bondsOf (G.T.ef ⁻¹' ΩD) μ →
      supportedConfigValue G.T' (G.T'.ef ⁻¹' ΩD') U' (G.τ.σ μ) (G.τ.map x) =
        supportedConfigValue G.T (G.T.ef ⁻¹' ΩD) U μ x)
    (hg : G.τ.σ = 1 ∨ ∀ c : LBond (M), c ∈ BlockFormDirichlet.retainedLayerBonds (M) ((M).ef '' (G.T.ef ⁻¹' ΩD)) →
      ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ (radL (SequenceAverages.hS G.T) c.1.1 0 : ℤ)) →
        LevGood (SequenceAverages.hS (M)) (M).mT (M).k (supportedConfigValue G.T (G.T.ef ⁻¹' ΩD) U)
          (ofs (initialFine (M) c) v) c.1.1)
    (hcrit : SupportedCriticalField (RT) hG (G.T.ef ⁻¹' ΩD) U) :
    SupportedCriticalField (RT') hG (G.T'.ef ⁻¹' ΩD') U' := by
  dsimp only [SupportedCriticalField] at hcrit ⊢
  intro A₁' hreal' hvan' hQ'
  -- the continuations agree on the boxes about corresponding sites
  have hag : ∀ x ∈ G.X, ∀ r : ℕ, 2 * (r + 1) < SequenceAverages.N0 G.T → 2 * (r + 1) < SequenceAverages.N0 G.T' →
      AgreeP G.τ.σ (supportedConfigValue G.T (G.T.ef ⁻¹' ΩD) U) (supportedConfigValue G.T' (G.T'.ef ⁻¹' ΩD') U') x
        (G.τ.map x) r := fun x hx r hr hr' =>
    G.supported_agree' hWX U hW' U' hUU hx hr hr'
  have hvan'' : ∀ μ y, y ∉ bondsOf (G.τ.map '' (G.T.ef ⁻¹' ΩD)) μ → A₁' μ y = 0 := by
    rw [hW']; exact hvan'
  -- the pull-back is a test form of the first setting
  have hr : ∀ μ x, G.pullBonds (G.T.ef ⁻¹' ΩD) A₁' μ x ∈ Gg.lie := fun μ x => by
    unfold pullBonds
    split_ifs
    · exact hreal' _ _
    · exact Gg.zero_mem_lie
  have hv : ∀ μ x, x ∉ bondsOf (G.T.ef ⁻¹' ΩD) μ → G.pullBonds (G.T.ef ⁻¹' ΩD) A₁' μ x = 0 := fun μ x hx => by
    unfold pullBonds; rw [if_neg hx]
  have hq : ∀ c ∈ BlockFormDirichlet.retainedLayerBonds (RT) ((RT).ef '' (G.T.ef ⁻¹' ΩD)),
      SequenceAverages.Qseq (RT) (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
        (supportedConfigValue (RT) (G.T.ef ⁻¹' ΩD) U) (G.pullBonds (G.T.ef ⁻¹' ΩD) A₁') c = 0 := by
    intro c hc
    obtain ⟨hcW, hendW⟩ := rlb_ends (M) (L₀ := G.S.L) rfl (W := G.T.ef ⁻¹' ΩD) hc
    have hj : c.1.1 ≤ m := G.minSeq_scale_le hm hmc Z c
    have hcX := hWX hcW
    have hendX := hWX hendW
    have himg := G.rlb_image hm hm' hmc hmc' Z Z' hWX hΩ hΩX hmM hsm hsm' c hc hcX hendX
    have hW'' : (M').ef ⁻¹' ΩD' = G.τ.map '' (G.T.ef ⁻¹' ΩD) := hW'.symm
    have hin : G.minLbMap hm hm' hmc hmc' Z Z' hΩ hΩX hmM hsm hsm' c hcX hendX ∈
        BlockFormDirichlet.retainedLayerBonds (M') ((M').ef '' ((M').ef ⁻¹' ΩD')) := by
      rw [hW'']; exact himg
    have hrj := hrad c.1.1 hj
    have hrjZ : 2 * ((radL (SequenceAverages.hS G.T) c.1.1 0 : ℤ) + 1) < (SequenceAverages.N0 G.T : ℤ) := by
      exact_mod_cast hrj.1
    have hrjZ' : 2 * ((radL (SequenceAverages.hS G.T) c.1.1 0 : ℤ) + 1) < (SequenceAverages.N0 G.T' : ℤ) := by
      exact_mod_cast hrj.2
    have key := G.Qseq_minimal_cfg hm hm' hmc hmc' Z Z' hΩ hΩX hmM hsm hsm' c hcX hendX (hNbig c) (hNbig' c)
      (supportedConfigValue G.T (G.T.ef ⁻¹' ΩD) U) (supportedConfigValue G.T' (G.T'.ef ⁻¹' ΩD') U')
      (hag _ hcX _ hrj.1 hrj.2) (G.pullBonds (G.T.ef ⁻¹' ΩD) A₁') A₁'
      (fun v hv μ => G.pullBonds_agree hWX A₁' hvan'' hcX (fun i => by have := hv i; linarith)
        (fun i => by have := hv i; linarith) μ) (hg.imp_right fun g => g c hc)
    exact key.symm.trans (hQ' _ hin)
  have hzero := hcrit _ hr hv hq
  rw [← hzero]
  refine (pairForm1_apply' _ _ _).trans (Eq.trans ?_ (pairForm1_apply' _ _ _).symm)
  refine (Fintype.sum_equiv G.τ.σ _ _ fun μ => ?_).symm
  -- the terms at corresponding bonds
  have hterm : ∀ x ∈ bondsOf (G.T.ef ⁻¹' ΩD) μ,
      (aC (RT)) ^ 4 * ntr (G.pullBonds (G.T.ef ⁻¹' ΩD) A₁' μ x *
        supportCurrent (RT) hG (G.T.ef ⁻¹' ΩD) (supportedConfigValue (RT) (G.T.ef ⁻¹' ΩD) U) μ x) =
      (aC (RT')) ^ 4 * ntr (A₁' (G.τ.σ μ) (G.τ.map x) *
        supportCurrent (RT') hG (G.T'.ef ⁻¹' ΩD') (supportedConfigValue (RT') (G.T'.ef ⁻¹' ΩD') U')
          (G.τ.σ μ) (G.τ.map x)) := by
    intro x hx
    have hxX := hWX hx.1
    have hJ := G.supportCurrent_map hG hWX hxX
      (hag x hxX 4 (by have := G.N0_gt.1; omega) (by have := G.N0_gt.2; omega)) μ
    rw [hW'] at hJ
    have hA1 : G.pullBonds (G.T.ef ⁻¹' ΩD) A₁' μ x = A₁' (G.τ.σ μ) (G.τ.map x) := if_pos hx
    rw [hA1, show supportCurrent (RT') hG (G.T'.ef ⁻¹' ΩD') (supportedConfigValue (RT') (G.T'.ef ⁻¹' ΩD') U')
      (G.τ.σ μ) (G.τ.map x) = supportCurrent (RT) hG (G.T.ef ⁻¹' ΩD) (supportedConfigValue (RT) (G.T.ef ⁻¹' ΩD) U) μ x
      from hJ, show aC (RT') = aC (RT) from G.aC_eq]
  -- a nonzero term of the first sum sits at a bond of `W`
  have hnz : ∀ x, (aC (RT)) ^ 4 * ntr (G.pullBonds (G.T.ef ⁻¹' ΩD) A₁' μ x *
      supportCurrent (RT) hG (G.T.ef ⁻¹' ΩD) (supportedConfigValue (RT) (G.T.ef ⁻¹' ΩD) U) μ x) ≠ 0 →
      x ∈ bondsOf (G.T.ef ⁻¹' ΩD) μ := fun x h => by
    by_contra hx
    apply h
    rw [hv μ x hx, zero_mul]
    simp [ntr]
  simp only [wpair, LinearMap.mk₂_apply]
  refine Finset.sum_bij_ne_zero (fun x _ _ => G.τ.map x) (fun _ _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro a _ ha b _ hb he
    exact G.τ.injOn (hWX (hnz a ha).1) (hWX (hnz b hb).1) he
  · intro b' _ hb'
    have hb'W : b' ∈ bondsOf (G.τ.map '' (G.T.ef ⁻¹' ΩD)) (G.τ.σ μ) := by
      by_contra hx
      apply hb'
      rw [hvan'' _ b' hx, zero_mul]
      simp [ntr]
    obtain ⟨x, hx, rfl⟩ := G.bondsOf_pre hWX hb'W
    refine ⟨x, Finset.mem_univ _, ?_, rfl⟩
    rw [hterm x hx]
    exact hb'
  · intro a _ ha
    exact hterm a (hnz a ha)

include hΩ hΩX hmM hsm hsm' in
/-- **The move of a transported form is critical on the transported support if the move of the form is critical on
the support**: `supportedCritical_push` for the restrictions of `e^{i a A₀}` and `e^{i a τ_* A₀}`, which agree at
corresponding bonds of the supports. -/
theorem critical_transport [NeZero N] {Gg : GaugeGroup N} (hG : Gg.LieInput)
    (ΩD : Set (Tor (ellT G.T.L G.T.mT))) (ΩD' : Set (Tor (ellT G.T'.L G.T'.mT)))
    (hWX : G.T.ef ⁻¹' ΩD ⊆ G.X) (hW' : G.τ.map '' (G.T.ef ⁻¹' ΩD) = G.T'.ef ⁻¹' ΩD')
    (hrad : ∀ j ≤ m, 2 * (radL (SequenceAverages.hS G.T) j 0 + 1) < SequenceAverages.N0 G.T ∧
      2 * (radL (SequenceAverages.hS G.T) j 0 + 1) < SequenceAverages.N0 G.T')
    (hNbig : ∀ c : LBond (M), ∀ j < c.1.1, 2 * ((7 * SequenceAverages.hS (M) + 2 : ℕ) : ℤ) <
      (MultiscaleAverages.nn (SequenceAverages.hS (M)) (M).mT (M).k j : ℤ))
    (hNbig' : ∀ c : LBond (M), ∀ j < c.1.1, 2 * ((7 * SequenceAverages.hS (M) + 2 : ℕ) : ℤ) <
      (MultiscaleAverages.nn (SequenceAverages.hS (M')) (M').mT (M').k j : ℤ))
    (A₀ : Form1 N (SequenceAverages.N0 G.T))
    (hg : G.τ.σ = 1 ∨ ∀ c : LBond (M), c ∈ BlockFormDirichlet.retainedLayerBonds (M) ((M).ef '' (G.T.ef ⁻¹' ΩD)) →
      ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ (radL (SequenceAverages.hS G.T) c.1.1 0 : ℤ)) →
        LevGood (SequenceAverages.hS (M)) (M).mT (M).k (supportedConfigValue G.T (G.T.ef ⁻¹' ΩD)
          (restrictSupport (RT) (G.T.ef ⁻¹' ΩD) (moveC oneC (aC (RT) • A₀)))) (ofs (initialFine (M) c) v) c.1.1)
    (hcrit : SupportedCriticalField (RT) hG (G.T.ef ⁻¹' ΩD)
      (restrictSupport (RT) (G.T.ef ⁻¹' ΩD) (moveC oneC (aC (RT) • A₀)))) :
    SupportedCriticalField (RT') hG (G.T'.ef ⁻¹' ΩD')
      (restrictSupport (RT') (G.T'.ef ⁻¹' ΩD')
        (moveC oneC (aC (RT') • G.τ.transportF1L (G.T.ef ⁻¹' ΩD) A₀))) := by
  refine G.supportedCritical_push hm hm' hmc hmc' Z Z' hΩ hΩX hmM hsm hsm' hm₁ hG ΩD ΩD' hWX hW' hrad hNbig hNbig'
    _ _ (fun μ x hx => ?_) hg hcrit
  have hx' : G.τ.map x ∈ bondsOf (G.T'.ef ⁻¹' ΩD') (G.τ.σ μ) := hW' ▸ G.bondsOf_map hWX hx
  unfold supportedConfigValue
  rw [dif_pos (show (G.τ.σ μ, G.τ.map x) ∈ supportBondSet G.T' (G.T'.ef ⁻¹' ΩD') from hx'),
    dif_pos (show (μ, x) ∈ supportBondSet G.T (G.T.ef ⁻¹' ΩD) from hx)]
  have hv : (aC (RT') • G.τ.transportF1L (G.T.ef ⁻¹' ΩD) A₀) (G.τ.σ μ) (G.τ.map x) = (aC (RT) • A₀) μ x := by
    rw [Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, GridMap.transportF1L_apply,
      G.τ.transportL_map_mem _ (hWX hx.1) hx.1]
    exact congrArg (· • A₀ μ x) G.aC_eq
  show expU (Complex.I • (aC (RT') • G.τ.transportF1L (G.T.ef ⁻¹' ΩD) A₀) (G.τ.σ μ) (G.τ.map x)) *
      (oneC : Config N (SequenceAverages.N0 G.T')) (G.τ.σ μ) (G.τ.map x) =
    expU (Complex.I • (aC (RT) • A₀) μ x) * (oneC : Config N (SequenceAverages.N0 G.T)) μ x
  rw [hv]
  rfl

end WGrid
end GridMaps
end CoreLean

end
