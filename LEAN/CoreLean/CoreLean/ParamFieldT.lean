module

public import CoreLean.ParamFieldR
public import CoreLean.ParamFieldS

@[expose] public section

/-!
# `prop:parameter-field`(vi): the fixed point and the solution are covariant

At a pair `(V, s, op)` and a pair `(V^u, Ad_us, op')` whose triple is conjugated, with the remainder of the constraint
covariant on the arguments which occur: the map of the fixed point is covariant (`tripleFixedMapCan_gauge`), the
canonical fixed point at the transformed pair is the conjugate of the given one (`tripleFcan_gauge`), and so is the
reconstructed solution (`tripleSolCan_gauge`), for data `𝔄 = H₀𝔟` and forces with `‖𝔄‖ ≤ a₅/16`, `‖𝔣‖ ≤ a₅/64` and
`2‖𝔣‖ + C₇(γ‖𝔄‖ + ‖𝔄‖²) ≤ a₅/16`, so that the conjugates lie in the balls of uniqueness.
-/

open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal SequenceOperators ConcretePairing PairConcrete
  MultiscaleAverages Filter Topology

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "u[" A "]" => landauValueNorm (fun _ => 1) (-1) A

/-- `Ad_u` on the supported fine space. -/
def spaceAd (hG : G.LieInput) (Z : Set Torus) {u : Site (SequenceAverages.N0 S) → GLN}
    (hu : ∀ x, u x ∈ G.complexified) (A : retainedTripleFineSpace hG Z) : retainedTripleFineSpace hG Z :=
  ⟨AdF1 u A.val, by
    obtain ⟨B, hB⟩ := A.property
    exact ⟨AdF1 u B, by rw [piF1_AdF1_site hG _ hu, hB]⟩⟩

theorem spaceAd_val (hG : G.LieInput) (Z : Set Torus) {u : Site (SequenceAverages.N0 S) → GLN}
    (hu : ∀ x, u x ∈ G.complexified) (A : retainedTripleFineSpace hG Z) : (spaceAd hG Z hu A).val = AdF1 u A.val :=
  rfl

/-- The compression is covariant. -/
theorem compress_AdF1 (hG : G.LieInput) (Z : Set Torus) {u : Site (SequenceAverages.N0 S) → GLN}
    (hu : ∀ x, u x ∈ G.complexified) (X : Forms) :
    (retainedTripleCompress hG Z (AdF1 u X)).val = AdF1 u (retainedTripleCompress hG Z X).val :=
  piF1_AdF1_site hG _ hu X

theorem AdF1_neg_add_sub (u : Site (SequenceAverages.N0 S) → GLN) (a b c : Forms) :
    -AdF1 u a + AdF1 u b - AdF1 u c = AdF1 u (-a + b - c) := by
  funext μ x; simp only [AdF1, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Ad_add, Ad_sub, Ad_neg]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {hG : G.LieInput} {Z : Set (Tor (ellT S.L S.mT))}
  {q₀ : E} {V V' : E → Config N (SequenceAverages.N0 S)}
  {s s' : E → Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)}
  {op op' : E → RetainedTripleSetOperators hG Z}
  {β B θ γ c₄ κ κ' a₅ C₇ ρ : ℝ}
  {D D' : E × retainedTripleFineSpace hG Z → (retainedTripleSetRows Z → Matrix (Fin N) (Fin N) ℂ)}

/-- **The canonical fixed point**: in the ball, a fixed point of the canonical map, with the bound of the conclusions. -/
theorem tripleFcan_spec (hFP : RetainedTripleSetFixedPointsAtD hG Z q₀ V s op β B θ γ c₄ κ κ' a₅ C₇ D)
    (ha₅ : 0 < a₅) (h4 : 4 * a₅ ≤ retainedLinearisingRadius S.L c₄ κ κ' B) {Abar f : retainedTripleFineSpace hG Z}
    (hAbar : landauFieldNorm (V q₀) (fun _ => 1) Abar.val ≤ a₅)
    (hf : landauFieldNorm (V q₀) (fun _ => 1) f.val ≤ a₅ / 4) :
    let a₃ := retainedLinearisingRadius S.L c₄ κ κ' B
    let F := tripleFcan hG Z (V q₀) (s q₀) (op q₀) a₃ a₅ Abar f
    landauFieldNorm (V q₀) (fun _ => 1) F.val ≤ a₅ ∧
      tripleFixedMapCan hG Z (V q₀) (s q₀) (op q₀) a₃ Abar f F = F ∧
      landauFieldNorm (V q₀) (fun _ => 1) F.val ≤ 2 * landauFieldNorm (V q₀) (fun _ => 1) f.val +
        C₇ * (γ * landauFieldNorm (V q₀) (fun _ => 1) Abar.val + landauFieldNorm (V q₀) (fun _ => 1) Abar.val ^ 2) := by
  intro a₃ F
  have hFP' := hFP
  unfold RetainedTripleSetFixedPointsAtD RetainedTripleFixedPointsForAtD at hFP'
  obtain ⟨-, g, -, F₀, hF, -⟩ := hFP'
  obtain ⟨-, -, hFb, hFfix, -, -, -, hFbd, -⟩ := hF Abar f hAbar hf
  have hconv : ∀ A : retainedTripleFineSpace hG Z, landauFieldNorm (V q₀) (fun _ => 1) A.val ≤ a₅ →
      -f + (op q₀).green (retainedTripleCompress hG Z (retainedTripleSetQuadraticOperator hG Z (V q₀)
          (retainedTripleSource (V q₀) (s q₀)) (op q₀) Abar.val)) -
        (op q₀).green (retainedTripleSetGradient hG Z (V q₀) (retainedTripleSource (V q₀) (s q₀)) (op q₀)
          (fun X => D (q₀, retainedTripleCompress hG Z X)) (A + Abar)) =
      tripleFixedMapCan hG Z (V q₀) (s q₀) (op q₀) a₃ Abar f A := by
    intro A hA
    refine tripleFixedMapCan_eq_of_germ (tripleDcan_germ_base hFP ?_)
    have h3 : ((A + Abar : retainedTripleFineSpace hG Z) : Forms) = A.val + Abar.val := rfl
    rw [retainedTripleCompress_self, h3]
    have h1 := u_le_landauFieldNorm (V q₀) (A.val + Abar.val)
    have h2 := landauFieldNorm_add_le (V q₀) (fun _ => 1) (fun _ => zero_le_one) A.val Abar.val
    linarith only [h1, h2, hA, hAbar, h4, ha₅]
  have hfix : tripleFixedMapCan hG Z (V q₀) (s q₀) (op q₀) a₃ Abar f (F₀ (q₀, Abar, f)) = F₀ (q₀, Abar, f) :=
    (hconv _ hFb).symm.trans hFfix
  have hcan : F = F₀ (q₀, Abar, f) := tripleFcan_eq_of hFP ha₅ h4 hAbar hf _ hFb hfix
  rw [hcan]
  exact ⟨hFb, hfix, hFbd⟩

/-- **The map of the fixed point is covariant** at a point `A + 𝔄` of size below a sixteenth of the radius. -/
theorem tripleFixedMapCan_gauge (hFP : RetainedTripleSetFixedPointsAtD hG Z q₀ V s op β B θ γ c₄ κ κ' a₅ C₇ D)
    (hX : ∀ A : retainedTripleFineSpace hG Z, u[A.val] ≤ retainedLinearisingRadius S.L c₄ κ κ' B →
      retainedTripleSetLayerNorm Z (fun _ => 1) (D (q₀, A)) ≤ u[A.val])
    (hFP' : RetainedTripleSetFixedPointsAtD hG Z q₀ V' s' op' β B θ γ c₄ κ κ' a₅ C₇ D')
    {u : Site (SequenceAverages.N0 S) → GLN} (hu : ∀ x, u x ∈ G.complexified)
    (h16 : ∀ x (Y : Mat), ‖Ad (u x) Y‖ ≤ 16 * ‖Y‖) (hρ : ρ ≤ retainedLinearisingRadius S.L c₄ κ κ' B / 16)
    (hn : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l)
    (hV : V' q₀ = (V q₀).gauge u)
    (hJ : retainedTripleSource ((V q₀).gauge u) (s' q₀) = AdF1 u (retainedTripleSource (V q₀) (s q₀)))
    (hQ : ∀ c : retainedTripleSetRows (S := S) Z,
      SFCov.QGood1 (hS S) S.mT S.k (V q₀) c.val.1.1 c.val.1.2.2 (crd S c.val.1.1 c.val.1.2.1) ∧
      SFCov.QGood1 (hS S) S.mT S.k ((V q₀).gauge u) c.val.1.1 c.val.1.2.2 (crd S c.val.1.1 c.val.1.2.1))
    (hH : ∀ ν, ((op' q₀).H (rowAd Z u ν)).val = AdF1 u ((op q₀).H ν).val)
    (hg : ∀ g g' : retainedTripleFineSpace hG Z, g'.val = AdF1 u g.val →
      ((op' q₀).green g').val = AdF1 u ((op q₀).green g).val)
    (hRem : ∀ (A : retainedTripleFineSpace hG Z) (ν : retainedTripleSetRows Z → Mat),
      u[A.val] ≤ ρ → retainedTripleSetLayerNorm Z (fun _ => 1) ν ≤ ρ →
      (∀ c, ν c ∈ G.lieC) →
      retainedTripleSetRemainder Z (V' q₀) (AdF1 u (A - (op q₀).H ν).val) =
        rowAd Z u (retainedTripleSetRemainder Z (V q₀) (A - (op q₀).H ν).val))
    (Abar f A Abar' f' : retainedTripleFineSpace hG Z) (hAbar' : Abar'.val = AdF1 u Abar.val)
    (hf' : f'.val = AdF1 u f.val) (hsmall : u[(A + Abar).val] < ρ) :
    (tripleFixedMapCan hG Z (V' q₀) (s' q₀) (op' q₀) (retainedLinearisingRadius S.L c₄ κ κ' B) Abar' f'
        (spaceAd hG Z hu A)).val =
      AdF1 u (tripleFixedMapCan hG Z (V q₀) (s q₀) (op q₀) (retainedLinearisingRadius S.L c₄ κ κ' B)
        Abar f A).val := by
  set a₃ := retainedLinearisingRadius S.L c₄ κ κ' B
  -- the germ of the linearising step
  have hgerm : ∀ᶠ X in 𝓝 (A + Abar).val,
      tripleDcan hG Z ((V q₀).gauge u) (op' q₀) a₃ (retainedTripleCompress hG Z (AdF1 u X)) =
        rowAd Z u (tripleDcan hG Z (V q₀) (op q₀) a₃ (retainedTripleCompress hG Z X)) := by
    have hc : Continuous fun X : Forms => u[(retainedTripleCompress hG Z X).val] :=
      (continuous_landauValueNorm (fun _ => 1) (-1)).comp continuous_retainedTripleCompress
    have hlt : u[(retainedTripleCompress hG Z (A + Abar).val).val] < ρ := by
      rw [retainedTripleCompress_self]; exact hsmall
    filter_upwards [hc.continuousAt.eventually (gt_mem_nhds hlt)] with X hX'
    have h := tripleDcan_gauge hFP hX hFP' hu h16 hρ hH hRem (retainedTripleCompress hG Z X)
      (retainedTripleCompress hG Z (AdF1 u X)) (compress_AdF1 hG Z hu X) hX'.le
    rwa [hV] at h
  -- the three terms
  have hq : (retainedTripleCompress hG Z (retainedTripleSetQuadraticOperator hG Z ((V q₀).gauge u)
      (AdF1 u (retainedTripleSource (V q₀) (s q₀))) (op' q₀) Abar'.val)).val =
      AdF1 u (retainedTripleCompress hG Z (retainedTripleSetQuadraticOperator hG Z (V q₀)
        (retainedTripleSource (V q₀) (s q₀)) (op q₀) Abar.val)).val := by
    rw [hAbar', tripleSetQuadOp_gauge hG Z (V q₀) hu hn hQ hH, compress_AdF1 hG Z hu]
  have hgr := tripleSetGradient_gauge hG Z (V q₀) hu hn hQ hH (retainedTripleSource (V q₀) (s q₀))
    (D := fun X => tripleDcan hG Z (V q₀) (op q₀) a₃ (retainedTripleCompress hG Z X))
    (D' := fun X => tripleDcan hG Z ((V q₀).gauge u) (op' q₀) a₃ (retainedTripleCompress hG Z X))
    (A + Abar) (spaceAd hG Z hu A + Abar')
    (by rw [Submodule.coe_add, spaceAd_val, hAbar', Submodule.coe_add]; funext μ x; simp only [AdF1, Pi.add_apply, Ad_add])
    hgerm
  unfold tripleFixedMapCan
  rw [hV, hJ, Submodule.coe_sub, Submodule.coe_add, Submodule.coe_neg, hf',
    hg _ _ hq, hg _ _ hgr, Submodule.coe_sub, Submodule.coe_add, Submodule.coe_neg, AdF1_neg_add_sub]

/-- **The canonical fixed point is covariant** for `‖𝔄‖ ≤ a₅/16`, `‖𝔣‖ ≤ a₅/64` and `2‖𝔣‖ + C₇(γ‖𝔄‖ + ‖𝔄‖²) ≤ a₅/16`. -/
theorem tripleFcan_gauge (hFP : RetainedTripleSetFixedPointsAtD hG Z q₀ V s op β B θ γ c₄ κ κ' a₅ C₇ D)
    (hX : ∀ A : retainedTripleFineSpace hG Z, u[A.val] ≤ retainedLinearisingRadius S.L c₄ κ κ' B →
      retainedTripleSetLayerNorm Z (fun _ => 1) (D (q₀, A)) ≤ u[A.val])
    (hFP' : RetainedTripleSetFixedPointsAtD hG Z q₀ V' s' op' β B θ γ c₄ κ κ' a₅ C₇ D')
    {u : Site (SequenceAverages.N0 S) → GLN} (hu : ∀ x, u x ∈ G.complexified)
    (h16 : ∀ x (Y : Mat), ‖Ad (u x) Y‖ ≤ 16 * ‖Y‖) (hρ : ρ ≤ retainedLinearisingRadius S.L c₄ κ κ' B / 16)
    (hn : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l)
    (hV : V' q₀ = (V q₀).gauge u)
    (hJ : retainedTripleSource ((V q₀).gauge u) (s' q₀) = AdF1 u (retainedTripleSource (V q₀) (s q₀)))
    (hQ : ∀ c : retainedTripleSetRows (S := S) Z,
      SFCov.QGood1 (hS S) S.mT S.k (V q₀) c.val.1.1 c.val.1.2.2 (crd S c.val.1.1 c.val.1.2.1) ∧
      SFCov.QGood1 (hS S) S.mT S.k ((V q₀).gauge u) c.val.1.1 c.val.1.2.2 (crd S c.val.1.1 c.val.1.2.1))
    (hH : ∀ ν, ((op' q₀).H (rowAd Z u ν)).val = AdF1 u ((op q₀).H ν).val)
    (hg : ∀ g g' : retainedTripleFineSpace hG Z, g'.val = AdF1 u g.val →
      ((op' q₀).green g').val = AdF1 u ((op q₀).green g).val)
    (hRem : ∀ (A : retainedTripleFineSpace hG Z) (ν : retainedTripleSetRows Z → Mat),
      u[A.val] ≤ ρ → retainedTripleSetLayerNorm Z (fun _ => 1) ν ≤ ρ →
      (∀ c, ν c ∈ G.lieC) →
      retainedTripleSetRemainder Z (V' q₀) (AdF1 u (A - (op q₀).H ν).val) =
        rowAd Z u (retainedTripleSetRemainder Z (V q₀) (A - (op q₀).H ν).val))
    (ha₅ : 0 < a₅) (h4 : 4 * a₅ ≤ retainedLinearisingRadius S.L c₄ κ κ' B)
    (Abar f Abar' f' : retainedTripleFineSpace hG Z) (hAbar' : Abar'.val = AdF1 u Abar.val)
    (hf' : f'.val = AdF1 u f.val)
    (hAbar : landauFieldNorm (V q₀) (fun _ => 1) Abar.val ≤ a₅ / 16)
    (hf : landauFieldNorm (V q₀) (fun _ => 1) f.val ≤ a₅ / 64)
    (hF16 : 2 * landauFieldNorm (V q₀) (fun _ => 1) f.val + C₇ * (γ * landauFieldNorm (V q₀) (fun _ => 1) Abar.val +
      landauFieldNorm (V q₀) (fun _ => 1) Abar.val ^ 2) ≤ a₅ / 16)
    (hFρ : 2 * landauFieldNorm (V q₀) (fun _ => 1) f.val + C₇ * (γ * landauFieldNorm (V q₀) (fun _ => 1) Abar.val +
      landauFieldNorm (V q₀) (fun _ => 1) Abar.val ^ 2) + landauFieldNorm (V q₀) (fun _ => 1) Abar.val < ρ) :
    tripleFcan hG Z (V' q₀) (s' q₀) (op' q₀) (retainedLinearisingRadius S.L c₄ κ κ' B) a₅ Abar' f' =
      spaceAd hG Z hu (tripleFcan hG Z (V q₀) (s q₀) (op q₀) (retainedLinearisingRadius S.L c₄ κ κ' B) a₅ Abar f) := by
  set a₃ := retainedLinearisingRadius S.L c₄ κ κ' B
  set F := tripleFcan hG Z (V q₀) (s q₀) (op q₀) a₃ a₅ Abar f
  obtain ⟨-, hfix, hbd⟩ := tripleFcan_spec hFP ha₅ h4 (hAbar.trans (by linarith only [ha₅]))
    (hf.trans (by linarith only [ha₅]))
  have hF : landauFieldNorm (V q₀) (fun _ => 1) F.val ≤ a₅ / 16 := hbd.trans hF16
  have hsmall : u[(F + Abar).val] < ρ := by
    have h1 := u_le_landauFieldNorm (V q₀) (F.val + Abar.val)
    have h2 := landauFieldNorm_add_le (V q₀) (fun _ => 1) (fun _ => zero_le_one) F.val Abar.val
    have h3 : ((F + Abar : retainedTripleFineSpace hG Z) : Forms) = F.val + Abar.val := rfl
    rw [h3]
    linarith only [h1, h2, hbd, hFρ]
  have hmap := tripleFixedMapCan_gauge hFP hX hFP' hu h16 hρ hn hV hJ hQ hH hg hRem Abar f F Abar' f' hAbar' hf' hsmall
  rw [hfix] at hmap
  have hfix' : tripleFixedMapCan hG Z (V' q₀) (s' q₀) (op' q₀) a₃ Abar' f' (spaceAd hG Z hu F) =
      spaceAd hG Z hu F := Subtype.ext hmap
  have hn16 : ∀ X : Forms, landauFieldNorm (V' q₀) (fun _ => 1) (AdF1 u X) ≤
      16 * landauFieldNorm (V q₀) (fun _ => 1) X := fun X => by
    rw [hV]; exact landauFieldNorm_gauge_le (V q₀) _ (fun _ => zero_le_one) h16 X
  have hA' : landauFieldNorm (V' q₀) (fun _ => 1) Abar'.val ≤ a₅ := by
    rw [hAbar']; exact (hn16 _).trans (by linarith only [hAbar])
  have hf'' : landauFieldNorm (V' q₀) (fun _ => 1) f'.val ≤ a₅ / 4 := by
    rw [hf']; exact (hn16 _).trans (by linarith only [hf])
  have hF' : landauFieldNorm (V' q₀) (fun _ => 1) (spaceAd hG Z hu F).val ≤ a₅ := by
    rw [spaceAd_val]; exact (hn16 _).trans (by linarith only [hF])
  exact tripleFcan_eq_of hFP' ha₅ h4 hA' hf'' _ hF' hfix'

/-- **The reconstructed solution is covariant**: `ℋ'(Ad_u𝔟; Ad_u𝔣) = Ad_uℋ(𝔟; 𝔣)`. -/
theorem tripleSolCan_gauge (hFP : RetainedTripleSetFixedPointsAtD hG Z q₀ V s op β B θ γ c₄ κ κ' a₅ C₇ D)
    (hX : ∀ A : retainedTripleFineSpace hG Z, u[A.val] ≤ retainedLinearisingRadius S.L c₄ κ κ' B →
      retainedTripleSetLayerNorm Z (fun _ => 1) (D (q₀, A)) ≤ u[A.val])
    (hFP' : RetainedTripleSetFixedPointsAtD hG Z q₀ V' s' op' β B θ γ c₄ κ κ' a₅ C₇ D')
    {u : Site (SequenceAverages.N0 S) → GLN} (hu : ∀ x, u x ∈ G.complexified)
    (h16 : ∀ x (Y : Mat), ‖Ad (u x) Y‖ ≤ 16 * ‖Y‖) (hρ : ρ ≤ retainedLinearisingRadius S.L c₄ κ κ' B / 16)
    (hn : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l)
    (hV : V' q₀ = (V q₀).gauge u)
    (hJ : retainedTripleSource ((V q₀).gauge u) (s' q₀) = AdF1 u (retainedTripleSource (V q₀) (s q₀)))
    (hQ : ∀ c : retainedTripleSetRows (S := S) Z,
      SFCov.QGood1 (hS S) S.mT S.k (V q₀) c.val.1.1 c.val.1.2.2 (crd S c.val.1.1 c.val.1.2.1) ∧
      SFCov.QGood1 (hS S) S.mT S.k ((V q₀).gauge u) c.val.1.1 c.val.1.2.2 (crd S c.val.1.1 c.val.1.2.1))
    (hH : ∀ ν, ((op' q₀).H (rowAd Z u ν)).val = AdF1 u ((op q₀).H ν).val)
    (hH₀ : ∀ ν, ((op' q₀).H₀ (rowAd Z u ν)).val = AdF1 u ((op q₀).H₀ ν).val)
    (hg : ∀ g g' : retainedTripleFineSpace hG Z, g'.val = AdF1 u g.val →
      ((op' q₀).green g').val = AdF1 u ((op q₀).green g).val)
    (hRem : ∀ (A : retainedTripleFineSpace hG Z) (ν : retainedTripleSetRows Z → Mat),
      u[A.val] ≤ ρ → retainedTripleSetLayerNorm Z (fun _ => 1) ν ≤ ρ →
      (∀ c, ν c ∈ G.lieC) →
      retainedTripleSetRemainder Z (V' q₀) (AdF1 u (A - (op q₀).H ν).val) =
        rowAd Z u (retainedTripleSetRemainder Z (V q₀) (A - (op q₀).H ν).val))
    (ha₅ : 0 < a₅) (h4 : 4 * a₅ ≤ retainedLinearisingRadius S.L c₄ κ κ' B)
    (𝔟 : retainedTripleSetRows Z → Mat) (f f' : retainedTripleFineSpace hG Z) (hf' : f'.val = AdF1 u f.val)
    (hB : landauFieldNorm (V q₀) (fun _ => 1) ((op q₀).H₀ 𝔟).val ≤ a₅ / 16)
    (hf : landauFieldNorm (V q₀) (fun _ => 1) f.val ≤ a₅ / 64)
    (hF16 : 2 * landauFieldNorm (V q₀) (fun _ => 1) f.val + C₇ * (γ * landauFieldNorm (V q₀) (fun _ => 1)
      ((op q₀).H₀ 𝔟).val + landauFieldNorm (V q₀) (fun _ => 1) ((op q₀).H₀ 𝔟).val ^ 2) ≤ a₅ / 16)
    (hFρ : 2 * landauFieldNorm (V q₀) (fun _ => 1) f.val + C₇ * (γ * landauFieldNorm (V q₀) (fun _ => 1)
      ((op q₀).H₀ 𝔟).val + landauFieldNorm (V q₀) (fun _ => 1) ((op q₀).H₀ 𝔟).val ^ 2) +
      landauFieldNorm (V q₀) (fun _ => 1) ((op q₀).H₀ 𝔟).val < ρ) :
    (tripleSolCan hG Z (V' q₀) (s' q₀) (op' q₀) (retainedLinearisingRadius S.L c₄ κ κ' B) a₅ (rowAd Z u 𝔟) f').val =
      AdF1 u (tripleSolCan hG Z (V q₀) (s q₀) (op q₀) (retainedLinearisingRadius S.L c₄ κ κ' B) a₅ 𝔟 f).val := by
  set a₃ := retainedLinearisingRadius S.L c₄ κ κ' B
  set Bb := (op q₀).H₀ 𝔟
  set Bb' := (op' q₀).H₀ (rowAd Z u 𝔟)
  have hBB : Bb'.val = AdF1 u Bb.val := hH₀ 𝔟
  set F := tripleFcan hG Z (V q₀) (s q₀) (op q₀) a₃ a₅ Bb f
  have hFF := tripleFcan_gauge hFP hX hFP' hu h16 hρ hn hV hJ hQ hH hg hRem ha₅ h4 Bb f Bb' f' hBB hf' hB hf hF16 hFρ
  obtain ⟨-, -, hbd⟩ := tripleFcan_spec hFP ha₅ h4 (hB.trans (by linarith only [ha₅]))
    (hf.trans (by linarith only [ha₅]))
  have hF : landauFieldNorm (V q₀) (fun _ => 1) F.val ≤ a₅ / 16 := hbd.trans hF16
  have hAA : (spaceAd hG Z hu F + Bb').val = AdF1 u (F + Bb).val := by
    rw [Submodule.coe_add, spaceAd_val, hBB, Submodule.coe_add]
    funext μ x; simp only [AdF1, Pi.add_apply, Ad_add]
  have hsmall : u[(F + Bb).val] ≤ ρ := by
    have h1 := u_le_landauFieldNorm (V q₀) (F.val + Bb.val)
    have h2 := landauFieldNorm_add_le (V q₀) (fun _ => 1) (fun _ => zero_le_one) F.val Bb.val
    have h3 : ((F + Bb : retainedTripleFineSpace hG Z) : Forms) = F.val + Bb.val := rfl
    rw [h3]
    linarith only [h1, h2, hbd, hFρ]
  have hD := tripleDcan_gauge hFP hX hFP' hu h16 hρ hH hRem (F + Bb) (spaceAd hG Z hu F + Bb') hAA hsmall
  unfold tripleSolCan
  simp only
  rw [hFF, retainedTripleCompress_self, retainedTripleCompress_self, hD, Submodule.coe_sub, Submodule.coe_sub, hH, hAA]
  funext μ x; simp only [AdF1, Pi.sub_apply, Ad_sub]
  rfl

end WalkFamilies
end CoreLean
