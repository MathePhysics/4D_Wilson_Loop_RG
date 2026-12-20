import CoreLean.LAQuadOpTransport

/-! # The source of the triple under a grid map

BALABAN_CORE.tex, proof of `prop:localised-action`(ii), the grid maps. The force of the function of the triple is
`G̃(s)` applied to the compression of the current `𝐉 = D^*_𝐔K + D_𝐔ψ + p` of the quadruple (`retainedTripleSource`).
For quadruples which agree on the boxes of the radius `4` about the sites of `𝐞⁻¹Z` (`QBox4`), the currents agree at
the sites of `𝐞⁻¹Z` and their images: the differences `D^*_{𝐔,ν}` read the links and the forms at `x` and `x − e_ν`
(`val_agree`), `D_{𝐔,μ}` at `x` and `x + e_μ` (`source_carried`). The compression of a form is carried when the form
agrees at the sites of `𝐞⁻¹Z` (`compress_carried`): the compression reads the bonds of `Z`, which correspond
(`bondsOf_map_iff`).
* `QBox4`, `QBox4.box`, `source_carried`, `compress_carried`. -/

open scoped Classical Matrix.Norms.L2Operator Matrix

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies WalkBridge PartitionUnity WalkLocal SequenceOperators SequenceIndex
  BlockFormDirichlet.LayerBump LatticePaths ConcretePairing PairConcrete

namespace WGrid

variable {G : WGrid} {N : ℕ} [NeZero N] {GG : GaugeGroup N}
  {Z : Set (Tor (ellT G.T.L G.T.mT))} {Z' : Set (Tor (ellT G.T'.L G.T'.mT))}

variable (G) in
/-- **Two quadruples agree on the boxes of the radius `4`** about the sites of `𝐞⁻¹Z`. -/
def QBox4 (Z : Set (Tor (ellT G.T.L G.T.mT))) (Φ : Quad G.T N) (Φ' : Quad G.T' N) : Prop :=
  ∀ x ∈ G.T.ef ⁻¹' Z, ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ 4) → ofs x w ∈ G.X ∧
    (∀ μ, Φ'.U μ (G.τ.map (ofs x w)) = Φ.U μ (ofs x w)) ∧
    (∀ μ ν, Φ'.K μ ν (G.τ.map (ofs x w)) = Φ.K μ ν (ofs x w)) ∧
    Φ'.ψ (G.τ.map (ofs x w)) = Φ.ψ (ofs x w) ∧ (∀ μ, Φ'.p μ (G.τ.map (ofs x w)) = Φ.p μ (ofs x w))

lemma QBox4.box {Φ : Quad G.T N} {Φ' : Quad G.T' N} (h : G.QBox4 Z Φ Φ') : BoxAgree4 G Z Φ.U Φ'.U :=
  fun x hx w hw => ⟨(h x hx w hw).1, (h x hx w hw).2.1⟩

lemma abs_single_le (μ i : Fin 4) (c : ℤ) (hc : |c| ≤ 1) : |(Pi.single μ c : Fin 4 → ℤ) i| ≤ 1 := by
  by_cases hi : i = μ
  · subst hi; simpa using hc
  · simp [Pi.single_apply, hi]

omit [NeZero N] in
lemma source_apply (S : SeqDom) (V : Config N (SequenceAverages.N0 S)) (K : Form2 N (SequenceAverages.N0 S))
    (ψ : Form0 N (SequenceAverages.N0 S)) (p : Form1 N (SequenceAverages.N0 S)) (μ : Fin 4)
    (x : Site (SequenceAverages.N0 S)) :
    retainedTripleSource (S := S) V (K, ψ, p) μ x = Ds2 (aC S) V K μ x + D0 (aC S) V ψ μ x + p μ x := rfl

/-- The values of the quadruples at the sites `x + w`, `|w| ≤ 1`, and their images. -/
lemma QBox4.near (hZX : G.T.ef ⁻¹' Z ⊆ G.X) {Φ : Quad G.T N} {Φ' : Quad G.T' N} (h : G.QBox4 Z Φ Φ')
    {x : Site (SequenceAverages.N0 G.T)} (hx : x ∈ G.T.ef ⁻¹' Z) (w : Fin 4 → ℤ) (hw : ∀ i, |w i| ≤ 1) :
    G.τ.map (ofs x w) = ofs (G.τ.map x) w ∧
      (∀ μ ν, Φ'.K μ ν (ofs (G.τ.map x) w) = Φ.K μ ν (ofs x w)) ∧
      Φ'.ψ (ofs (G.τ.map x) w) = Φ.ψ (ofs x w) ∧ (∀ μ, Φ'.U μ (ofs (G.τ.map x) w) = Φ.U μ (ofs x w)) := by
  have hw4 : ∀ i, |w i| ≤ 4 := fun i => (hw i).trans (by norm_num)
  obtain ⟨hX, hU, hK, hψ, -⟩ := h x hx w hw4
  have e := G.map_ofs4 (hZX hx) hw4 hX
  exact ⟨e, fun μ ν => by rw [← e]; exact hK μ ν, by rw [← e]; exact hψ, fun μ => by rw [← e]; exact hU μ⟩

/-- `D^*_𝐔K` at the image of a site of `𝐞⁻¹Z`. -/
lemma Ds2_carried (a : ℂ) (hZX : G.T.ef ⁻¹' Z ⊆ G.X) {Φ : Quad G.T N} {Φ' : Quad G.T' N} (h : G.QBox4 Z Φ Φ')
    {x : Site (SequenceAverages.N0 G.T)} (hx : x ∈ G.T.ef ⁻¹' Z) (μ : Fin 4) :
    Ds2 a Φ'.U Φ'.K μ (G.τ.map x) = Ds2 a Φ.U Φ.K μ x := by
  have hA := h.box.agreeOn hZX hx
  have hK0 := (h.near hZX hx 0 (fun i => by simp)).2.1
  rw [ofs_zero, ofs_zero] at hK0
  unfold Ds2
  refine Finset.sum_congr rfl fun ν _ => ?_
  split_ifs
  · unfold Dbw
    have hv := val_agree hA 0 (fun i => by simp) ν false
    rw [ofs_zero, ofs_zero] at hv
    have hKm := (h.near hZX hx _ (fun i => abs_single_le ν i (-1) (by norm_num))).2.1
    rw [hv, sub_unit_eq_ofs, sub_unit_eq_ofs, hKm ν μ, hK0 ν μ]
  · rfl

/-- `D_𝐔ψ` at the image of a site of `𝐞⁻¹Z`. -/
lemma D0_carried (a : ℂ) (hZX : G.T.ef ⁻¹' Z ⊆ G.X) {Φ : Quad G.T N} {Φ' : Quad G.T' N} (h : G.QBox4 Z Φ Φ')
    {x : Site (SequenceAverages.N0 G.T)} (hx : x ∈ G.T.ef ⁻¹' Z) (μ : Fin 4) :
    D0 a Φ'.U Φ'.ψ μ (G.τ.map x) = D0 a Φ.U Φ.ψ μ x := by
  obtain ⟨-, -, hψ0, hU0⟩ := h.near hZX hx 0 (fun i => by simp)
  rw [ofs_zero, ofs_zero] at hψ0
  have hU := hU0 μ
  rw [ofs_zero, ofs_zero] at hU
  obtain ⟨-, -, hψ1, -⟩ := h.near hZX hx _ (fun i => abs_single_le μ i 1 (by norm_num))
  show Dfw a Φ'.U μ Φ'.ψ (G.τ.map x) = Dfw a Φ.U μ Φ.ψ x
  unfold Dfw
  rw [hU, add_unit_eq_ofs, add_unit_eq_ofs, hψ1, hψ0]

/-- **The currents of quadruples agreeing on the boxes agree** at the sites of `𝐞⁻¹Z` and their images. -/
lemma source_carried (hZX : G.T.ef ⁻¹' Z ⊆ G.X) {Φ : Quad G.T N} {Φ' : Quad G.T' N} (h : G.QBox4 Z Φ Φ') :
    ∀ x ∈ G.T.ef ⁻¹' Z, ∀ μ, retainedTripleSource (S := G.T') Φ'.U (Φ'.K, Φ'.ψ, Φ'.p) μ (G.τ.map x) =
      retainedTripleSource (S := G.T) Φ.U (Φ.K, Φ.ψ, Φ.p) μ x := by
  intro x hx μ
  have hp0 := (h x hx 0 (fun i => by simp)).2.2.2.2 μ
  rw [ofs_zero] at hp0
  rw [source_apply, source_apply, hp0, G.aC_eq, Ds2_carried _ hZX h hx μ, D0_carried _ hZX h hx μ]

/-- **The compression of a form agreeing at the sites of `𝐞⁻¹Z`** is the transported compression. -/
lemma compress_carried (hG : GG.LieInput) (hZX : G.T.ef ⁻¹' Z ⊆ G.X)
    (hZZ : G.τ.map '' (G.T.ef ⁻¹' Z) = G.T'.ef ⁻¹' Z') {J : Form1 N (SequenceAverages.N0 G.T)}
    {J' : Form1 N (SequenceAverages.N0 G.T')} (hJ : ∀ x ∈ G.T.ef ⁻¹' Z, ∀ μ, J' μ (G.τ.map x) = J μ x) :
    retainedTripleCompress (S := G.T') hG Z' J' = spaceMap hG hZX hZZ (retainedTripleCompress (S := G.T) hG Z J) := by
  have hc' : (retainedTripleCompress (S := G.T') hG Z' J').val = piF1 hG (G.T'.ef ⁻¹' Z') J' := rfl
  have hc : (retainedTripleCompress (S := G.T) hG Z J).val = piF1 hG (G.T.ef ⁻¹' Z) J := rfl
  apply Subtype.ext
  rw [spaceMap_val, hc', hc]
  funext μ y
  by_cases hex : ∃ x, x ∈ G.T.ef ⁻¹' Z ∩ G.X ∧ G.τ.map x = y
  · obtain ⟨x, ⟨hxZ, hxX⟩, rfl⟩ := hex
    rw [transportF1_apply_map hxX hxZ]
    by_cases hb : x ∈ bondsOf (G.T.ef ⁻¹' Z) μ
    · rw [piF1_apply_mem hG ((bondsOf_map_iff hZX hZZ hxX μ).2 hb), piF1_apply_mem hG hb, hJ x hxZ μ]
    · rw [piF1_apply_nmem hG (fun h => hb ((bondsOf_map_iff hZX hZZ hxX μ).1 h)), piF1_apply_nmem hG hb]
  · rw [transportF1_apply_nmem hex]
    refine piF1_apply_nmem hG fun hb => ?_
    obtain ⟨x, hxZ, hxy⟩ := exists_of_mem_Z' hZZ hb.1
    exact hex ⟨x, ⟨hxZ, hZX hxZ⟩, hxy⟩

end WGrid
end GridMaps
end CoreLean
