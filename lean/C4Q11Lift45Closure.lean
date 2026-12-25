import C4Q11DeepObstructions

open Finset OddFRS Q11
noncomputable section

local notation "V" => Fin 45
local notation "F" => ZMod 3

def IsSRG45 (B : V → V → ℕ) : Prop :=
  (∀ i j, B i j = B j i) ∧ (∀ i, B i i = 0) ∧ (∀ i j, B i j ≤ 1) ∧
  (∀ i, #{t | B i t = 1} = 12) ∧
  ∀ i j, i ≠ j → #{t | B i t = 1 ∧ B j t = 1} = 3

def HasReflectionF3Lift (B : V → V → ℕ) : Prop :=
  ∃ c : V → V → F, (∀ i j, c i j = c j i) ∧
    ∀ i j, i ≠ j → ∀ u v, u ≠ v → B i u = 1 → B j u = 1 → B i v = 1 → B j v = 1 →
      c i u - c j u ≠ c i v - c j v

/-- The images of zero and one determine the slope of a permutation of three letters. -/
def edgeSign (L : Lift45) (i j : V) : ℤ :=
  if L.B i j = 0 then 0 else if L.label i j 1 = L.label i j 0 + 1 then 1 else -1

private lemma sign_sq {x : ℤ} (h : x = 1 ∨ x = -1) : x * x = 1 := by
  rcases h with rfl|rfl <;> decide

private lemma pm_mul {x y : ℤ} (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1) :
    x*y = 1 ∨ x*y = -1 := by
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> decide

private lemma sign_cast {x y : ℤ} (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1)
    (e : (x : F) = (y : F)) : x = y := by
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> first | rfl | exact absurd e (by decide)

private lemma edge_unit (L : Lift45) {i j : V} (h : L.B i j ≠ 0) :
    edgeSign L i j = 1 ∨ edgeSign L i j = -1 := by
  simp only [edgeSign,if_neg h]
  split <;> simp

private abbrev lab (L : Lift45) (i j : V) (a : F) : F := L.label i j a

private lemma affine (L : Lift45) {i j : V} (h : L.B i j ≠ 0) (a : F) :
    lab L i j a = (edgeSign L i j : F) * a + lab L i j 0 := by
  have inj := (show Function.LeftInverse (L.label j i) (L.label i j) from L.inverse i j h).injective
  have rule : ∀ x y z : F, x ≠ y → x ≠ z → y ≠ z →
      let s : ℤ := if y = x + 1 then 1 else -1
      y = (s : F) * 1 + x ∧ z = (s : F) * 2 + x := by decide
  have e := rule (L.label i j 0) (L.label i j 1) (L.label i j 2)
    (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide))
  rw [edgeSign,if_neg h]
  rcases (show ∀ x : F, x = 0 ∨ x = 1 ∨ x = 2 by decide) a with rfl|rfl|rfl
  · simp
  · exact e.1
  · exact e.2

private lemma along_delta (L : Lift45) {i t j : V} (h : L.B i t ≠ 0) (k : L.B t j ≠ 0) :
    (L.along i t j 1 : F) - L.along i t j 0 = ((edgeSign L i t * edgeSign L t j : ℤ) : F) := by
  change lab L t j (lab L i t 1) - lab L t j (lab L i t 0) = _
  rw [affine L k,affine L k (lab L i t 0),affine L h 1,Int.cast_mul]
  ring

theorem edgeSign_symm (L : Lift45) (i j : V) : edgeSign L i j = edgeSign L j i := by
  by_cases h : L.B i j = 0
  · simp [edgeSign,← L.sym i j,h]
  have k : L.B j i ≠ 0 := by rwa [L.sym]
  have e := along_delta L h k
  simp only [Lift45.along,L.inverse i j h,sub_zero] at e
  have a := edge_unit L h
  have b := edge_unit L k
  have z := sign_cast (pm_mul a b) (Or.inl rfl : (1 : ℤ) = 1 ∨ (1 : ℤ) = -1)
    (by rw [Int.cast_one]; exact e.symm)
  rcases a with a|a <;> simp [a] at z ⊢ <;> omega

private lemma base_srg (L : Lift45) (many : #{i | L.p i = i} = 45) : IsSRG45 L.B := by
  obtain ⟨le,deg,com⟩ := q11_all_triangles_srg L many
  exact ⟨L.sym,L.diag,le,deg,fun i j h => (com i j h).1⟩

private lemma same_product (L : Lift45) (many : #{i | L.p i = i} = 45)
    {i j t u : V} (a : L.B i t = 1) (b : L.B j t = 1) (c : L.B i u = 1) (d : L.B j u = 1) :
    edgeSign L i t * edgeSign L j t = edgeSign L i u * edgeSign L j u := by
  by_cases ij : i = j
  · subst j
    rw [sign_sq (edge_unit L (a.trans_ne one_ne_zero)),sign_sq (edge_unit L (c.trans_ne one_ne_zero))]
  by_cases tu : t = u
  · rw [tu]
  obtain ⟨w,_,e⟩ := (q11_all_triangles_srg L many).2.2 i j ij |>.2 t u tu a b c d
  rw [edgeSign_symm L j t,edgeSign_symm L j u]
  have at' := a.trans_ne one_ne_zero
  have bt : L.B t j ≠ 0 := by rw [L.sym,b]; decide
  have cu := c.trans_ne one_ne_zero
  have du : L.B u j ≠ 0 := by rw [L.sym,d]; decide
  apply sign_cast (pm_mul (edge_unit L at') (edge_unit L bt))
    (pm_mul (edge_unit L cu) (edge_unit L du))
  rw [← along_delta L at' bt,← along_delta L cu du,e,e 0]
  exact (add_sub_add_right_eq_sub (L.along i t j 1 : F) (L.along i t j 0 : F) (w : F)).symm

private lemma odd_square_obstruction {R : Type} [CommRing R] (a : R)
    (bad : ∀ x : R, x*x ≠ a^45) (W : Matrix V V R)
    (sq : ∀ i j, ∑ k, W i k * W k j = if i = j then a else 0) : False := by
  have e : W * W = Matrix.diagonal (fun _ => a) := by
    ext i j
    rw [Matrix.mul_apply,Matrix.diagonal_apply,sq]
  apply bad W.det
  rw [← Matrix.det_mul,e,Matrix.det_diagonal,prod_const,card_univ,Fintype.card_fin]

/-- Neighborhoods form a symmetric design. After switching at a root, the
negative pairs on each block form a cut, empty on the blocks through the root. -/
private structure RootCut (r : V) where
  N : V → Finset V
  rev : ∀ {i b}, i ∈ N b ↔ b ∈ N i
  size : ∀ b, #(N b) = 12
  meet : ∀ {i j}, i ≠ j → #(N i ∩ N j) = 3
  f : V → V → ℕ
  diag : ∀ i, f i i = 0
  root : ∀ j, f r j = 0
  le : ∀ i j, f i j ≤ 1
  zero : ∀ b ∈ N r, ∀ i ∈ N b, ∀ j ∈ N b, f i j = 0
  cut : ∀ b, ∃ p : V → Bool, ∀ i ∈ N b, ∀ j ∈ N b, f i j = if p i = p j then 0 else 1

namespace RootCut
variable {r : V} (A : RootCut r)

private def mass (s : Finset V) := ∑ i ∈ s, ∑ j ∈ s, A.f i j

private lemma count (s : Finset V) :
    ∑ b, A.mass (s ∩ A.N b) = 3 * A.mass s := by
  have term (b) : A.mass (s ∩ A.N b) =
      ∑ i ∈ s, ∑ j ∈ s, if b ∈ A.N i ∩ A.N j then A.f i j else 0 := by
    unfold mass
    rw [← sum_ite_mem]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_ite_mem,← sum_const_zero (s := s) (M := ℕ),← sum_ite_irrel]
    refine sum_congr rfl fun j _ => ?_
    simp only [mem_inter,sum_const_zero,A.rev (i := i) (b := b),A.rev (i := j) (b := b)]
    by_cases h : b ∈ A.N i <;> simp [h]
  rw [sum_congr rfl (fun b _ => term b),sum_comm,mass,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_ite_mem,univ_inter,sum_const,smul_eq_mul]
  by_cases ij : i = j
  · simp [ij,A.diag]
  rw [A.meet ij]

private lemma partition_mass {s : Finset V} (p : V → Bool)
    (h : ∀ i ∈ s, ∀ j ∈ s, A.f i j = if p i = p j then 0 else 1) :
    A.mass s = 2 * #{i ∈ s | p i = true} * #{i ∈ s | ¬ p i = true} := by
  have row (i) (hi : i ∈ s) :
      ∑ j ∈ s, A.f i j = if p i then #{j ∈ s | ¬ p j = true} else #{j ∈ s | p j = true} := by
    split <;> rename_i e <;> rw [card_filter] <;> refine sum_congr rfl fun j hj => ?_ <;>
      rw [h i hi j hj] <;> cases hj' : p j <;> simp [e]
  unfold mass
  rw [sum_congr rfl row,sum_ite,sum_const,sum_const,smul_eq_mul,smul_eq_mul]
  ring

private lemma triple_bound {b : V} {s : Finset V} (hs : s ⊆ A.N b) (sz : #s = 3) :
    A.mass s ≤ 4 := by
  obtain ⟨p,h⟩ := A.cut b
  rw [A.partition_mass p (fun i hi j hj => h i (hs hi) j (hs hj))]
  have e := card_filter_add_card_filter_not (s := s) (fun i => p i = true)
  rw [sz] at e
  have le : #{i ∈ s | p i = true} ≤ 3 := by omega
  interval_cases #{i ∈ s | p i = true} <;> omega

/-- Two blocks through the root and a point of the part give distinct
triples inside the part, since the root lies outside the original block. -/
private lemma part_size {b : V} (hb : b ∉ A.N r) (s : Finset V) (ne : s.Nonempty)
    (sub : s ⊆ A.N b) (closed : ∀ i ∈ s, ∀ j ∈ A.N b, A.f i j = 0 → j ∈ s) :
    4 ≤ #s := by
  obtain ⟨i,hi⟩ := ne
  have rb := mt A.rev.mp hb
  have ri : r ≠ i := fun e => rb (e.symm ▸ sub hi)
  obtain ⟨a,c,d,ac,_,_,e⟩ := card_eq_three.mp (A.meet ri)
  have both (t) (ht : t ∈ A.N r ∩ A.N i) :
      #(A.N t ∩ A.N b) = 3 ∧ A.N t ∩ A.N b ⊆ s := by
    obtain ⟨tr,ti⟩ := mem_inter.mp ht
    refine ⟨A.meet (show t ≠ b from fun h => hb (h ▸ tr)),fun j hj => ?_⟩
    obtain ⟨jt,jb⟩ := mem_inter.mp hj
    exact closed i hi j jb (A.zero t tr i (A.rev.mp ti) j jt)
  have ha : a ∈ A.N r ∩ A.N i := by simp [e]
  have hc : c ∈ A.N r ∩ A.N i := by simp [e]
  obtain ⟨sa,ua⟩ := both a ha
  obtain ⟨sc,uc⟩ := both c hc
  by_contra! h
  have ea := eq_of_subset_of_card_le ua (by omega)
  have ec := eq_of_subset_of_card_le uc (by omega)
  have small : insert r s ⊆ A.N a ∩ A.N c := by
    refine insert_subset (mem_inter.mpr ⟨A.rev.mp (mem_inter.mp ha).1,A.rev.mp (mem_inter.mp hc).1⟩)
      (subset_inter ?_ ?_)
    · rw [← ea]; exact inter_subset_left
    · rw [← ec]; exact inter_subset_left
  have z := card_le_card small
  rw [A.meet ac,card_insert_of_notMem (fun hr => rb (sub hr))] at z
  have := card_le_card ua
  omega

private lemma mixed {b : V} (hb : b ∉ A.N r) (pos : 0 < A.mass (A.N b)) :
    64 ≤ A.mass (A.N b) := by
  obtain ⟨p,h⟩ := A.cut b
  rw [A.partition_mass p h] at pos ⊢
  have size := card_filter_add_card_filter_not (s := A.N b) (fun i => p i = true)
  rw [A.size] at size
  have lower (q : Bool → Prop) [DecidablePred q] (nz : 0 < #{i ∈ A.N b | q (p i)}) :
      4 ≤ #{i ∈ A.N b | q (p i)} := by
    refine A.part_size hb _ (card_pos.mp nz) (filter_subset _ _) ?_
    intro i hi j hj z
    obtain ⟨ib,qi⟩ := mem_filter.mp hi
    rw [h i ib j hj] at z
    split at z
    · rename_i eq
      exact mem_filter.mpr ⟨hj,eq ▸ qi⟩
    · contradiction
  have k := Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_right pos)
  have l := Nat.pos_of_mul_pos_left pos
  have a := lower (fun x => x = true) k
  have d := lower (fun x => ¬ x = true) l
  nlinarith

private lemma all_mixed {b : V} (pos : 0 < A.mass (A.N b)) :
    ∀ c ∈ (A.N r)ᶜ, 64 ≤ A.mass (A.N c) := by
  have emptyBlock (c) (hc : c ∈ A.N r) (s : Finset V) (sub : s ⊆ A.N c) :
      A.mass s = 0 :=
    sum_eq_zero fun i hi => sum_eq_zero fun j hj => A.zero c hc i (sub hi) j (sub hj)
  have hb : b ∉ A.N r := fun h => pos.ne' (emptyBlock b h _ Subset.rfl)
  have lo := A.mixed hb pos
  let S := (A.N r)ᶜ.erase b
  let m := fun c => A.mass (A.N b ∩ A.N c)
  have sz : #S = 32 := by rw [card_erase_of_mem (mem_compl.mpr hb),card_compl,A.size]; rfl
  have upper (c) (hc : c ∈ S) : m c ≤ 4 :=
    A.triple_bound inter_subset_left (A.meet (mem_erase.mp hc).1.symm)
  have eq : ∑ c ∈ S, m c = ∑ _c ∈ S, 4 := by
    have e : ∑ c, m c = 3 * A.mass (A.N b) := A.count (A.N b)
    have z : ∑ c ∈ A.N r, m c = 0 :=
      sum_eq_zero fun c hc => emptyBlock c hc _ inter_subset_right
    have self : m b = A.mass (A.N b) := by simp [m]
    rw [← sum_add_sum_compl (A.N r),z,zero_add,← sum_erase_add _ _ (mem_compl.mpr hb),self] at e
    apply le_antisymm (sum_le_sum upper)
    rw [sum_const,sz,smul_eq_mul]
    change (∑ c ∈ S, m c) + A.mass (A.N b) = _ at e
    omega
  intro c hc
  by_cases cb : c = b
  · exact cb.symm ▸ lo
  apply A.mixed (mem_compl.mp hc)
  have four := (sum_eq_sum_iff_of_le upper).mp eq c (mem_erase.mpr ⟨cb,hc⟩)
  have inc : m c ≤ A.mass (A.N c) := by
    unfold m mass
    exact (sum_le_sum (fun i _ => sum_le_sum_of_subset (f := A.f i)
      (inter_subset_right (s₁ := A.N b) (s₂ := A.N c)))).trans (sum_le_sum_of_subset inter_subset_right)
  omega

private lemma row_bound (i : V) (ri : r ≠ i) : ∑ j, A.f i j ≤ 16 := by
  obtain ⟨a,b,c,ab,ac,bc,e⟩ := card_eq_three.mp (A.meet ri)
  have ha : a ∈ A.N r ∩ A.N i := by simp [e]
  have hb : b ∈ A.N r ∩ A.N i := by simp [e]
  have hc : c ∈ A.N r ∩ A.N i := by simp [e]
  have both {t} (ht : t ∈ A.N r ∩ A.N i) : r ∈ A.N t ∧ i ∈ A.N t :=
    ⟨A.rev.mp (mem_inter.mp ht).1,A.rev.mp (mem_inter.mp ht).2⟩
  let U := (A.N a ∪ A.N b) ∪ A.N c
  have large : 29 ≤ #U := by
    have pair : ({r,i} : Finset V) ⊆ (A.N a ∩ A.N c) ∩ (A.N b ∩ A.N c) :=
      insert_subset (mem_inter.mpr ⟨mem_inter.mpr ⟨(both ha).1,(both hc).1⟩,
        mem_inter.mpr ⟨(both hb).1,(both hc).1⟩⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨mem_inter.mpr ⟨(both ha).2,(both hc).2⟩,
          mem_inter.mpr ⟨(both hb).2,(both hc).2⟩⟩))
    have z := card_le_card pair
    rw [card_pair ri] at z
    have x := card_union_add_card_inter (A.N a) (A.N b)
    have y := card_union_add_card_inter (A.N a ∩ A.N c) (A.N b ∩ A.N c)
    have w := card_union_add_card_inter (A.N a ∪ A.N b) (A.N c)
    rw [A.meet ab,A.size,A.size] at x
    rw [A.meet ac,A.meet bc] at y
    rw [union_inter_distrib_right,A.size] at w
    unfold U
    omega
  have zeroOn {t} (ht : t ∈ A.N r ∩ A.N i) := A.zero t (mem_inter.mp ht).1 i (both ht).2
  have emptyRow : ∑ j ∈ U, A.f i j = 0 := by
    apply sum_eq_zero
    intro j hj
    rcases mem_union.mp hj with h|h
    · exact (mem_union.mp h).elim (zeroOn ha j) (zeroOn hb j)
    exact zeroOn hc j h
  rw [← sum_add_sum_compl U,emptyRow,zero_add]
  have le := sum_le_card_nsmul Uᶜ (A.f i) 1 (fun j _ => A.le i j)
  apply le.trans
  rw [card_compl,Fintype.card_fin,smul_eq_mul,mul_one]
  omega

private lemma rows (nonzero : ∃ i j, A.f i j ≠ 0) :
    ∀ i, ∑ j, A.f i j = if r = i then 0 else 16 := by
  obtain ⟨i,j,h⟩ := nonzero
  have ij : i ≠ j := fun e => h (e ▸ A.diag j)
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < #(A.N i ∩ A.N j) by rw [A.meet ij]; decide)
  have pos : 0 < A.mass (A.N b) := by
    unfold mass
    exact lt_of_lt_of_le (Nat.pos_of_ne_zero h)
      ((single_le_sum (f := A.f i) (fun _ _ => Nat.zero_le _) (A.rev.mp (mem_inter.mp hb).2)).trans
        (single_le_sum (f := fun x => ∑ y ∈ A.N b, A.f x y) (fun _ _ => Nat.zero_le _)
          (A.rev.mp (mem_inter.mp hb).1)))
  have low := (sum_le_sum (A.all_mixed pos)).trans (sum_le_sum_of_subset (subset_univ _))
  have e := A.count univ
  simp only [univ_inter] at e
  rw [sum_const,card_compl,A.size,Fintype.card_fin,smul_eq_mul,e] at low
  have le (k) (_ : k ∈ (univ : Finset V)) : ∑ j, A.f k j ≤ if r = k then 0 else 16 := by
    split
    · subst k; simp [A.root]
    · exact A.row_bound k ‹_›
  have eq : A.mass univ = ∑ k, if r = k then 0 else 16 := by
    apply le_antisymm (sum_le_sum le)
    unfold mass at low
    rw [← sum_erase_add _ _ (mem_univ r),if_pos rfl,add_zero,
      sum_const_nat (fun k hk => if_neg (mem_erase.mp hk).1.symm),card_erase_of_mem (mem_univ r),
      card_univ,Fintype.card_fin]
    omega
  exact fun k => (sum_eq_sum_iff_of_le le).mp eq k (mem_univ _)

end RootCut

private def mismatch (M : V → V → ℤ) (r i j : V) : ℕ :=
  if M i j = M r i * M r j then 0 else 1

private lemma balanced_row (M : V → V → ℤ)
    (pm : ∀ i j, M i j = 1 ∨ M i j = -1) (sym : ∀ i j, M i j = M j i)
    (diag : ∀ i, M i i = 1) (cuts : ∀ r, ∃ A : RootCut r, A.f = mismatch M r) :
    ∃ r, ∀ i j, M i j = M r i * M r j := by
  by_contra! h
  have square (r i : V) :
      ∑ j, M r j * M j i = 13 * M r i + if r = i then 32 else 0 := by
    obtain ⟨A,ha⟩ := cuts r
    obtain ⟨u,v,ne⟩ := h r
    have rows := A.rows ⟨u,v,by rw [ha]; simp [mismatch,ne]⟩ i
    rw [ha] at rows
    have term (j : V) : M r j * M j i = M r i * (1 - 2 * (mismatch M r i j : ℤ)) := by
      rw [sym j i,mismatch]
      rcases pm r i with x|x <;> rcases pm r j with y|y <;> rcases pm i j with z|z <;>
        simp [x,y,z]
    rw [sum_congr rfl (fun j _ => term j),← mul_sum,sum_sub_distrib,← mul_sum,
      ← Nat.cast_sum,rows,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    by_cases ri : r = i
    · subst i; norm_num [diag]
    norm_num [ri]
    ring
  let W : Matrix V V ℤ := Matrix.of fun i j => 2 * M i j - (if i = j then 13 else 0)
  have ws (i j) : ∑ k, W i k * W k j = if i = j then 297 else 0 := by
    have term (k) : W i k * W k j =
        4 * (M i k * M k j) - (if i = k then 26 * M k j else 0) -
        (if k = j then 26 * M i k else 0) + (if i = k then (if k = j then 169 else 0) else 0) := by
      simp only [W,Matrix.of_apply]
      split_ifs <;> ring
    rw [sum_congr rfl (fun k _ => term k),sum_add_distrib,sum_sub_distrib,sum_sub_distrib,
      ← mul_sum,square,sum_ite_eq,sum_ite_eq',sum_ite_eq]
    simp only [mem_univ,if_true]
    split <;> ring
  apply odd_square_obstruction (297 : ZMod 5) (by decide)
    (Matrix.of fun i j => (W i j : ZMod 5))
  intro i j
  simp only [Matrix.of_apply,← Int.cast_mul,← Int.cast_sum,ws]
  split <;> norm_num

private lemma shared (B : V → V → ℕ) (s : IsSRG45 B) (i j : V) :
    ∃ t, B i t = 1 ∧ B j t = 1 := by
  have pos : 0 < #{t | B i t = 1 ∧ B j t = 1} := by
    by_cases ij : i = j
    · simp [ij,s.2.2.2.1]
    rw [s.2.2.2.2 i j ij]; decide
  obtain ⟨t,ht⟩ := card_pos.mp pos
  exact ⟨t,(mem_filter.mp ht).2⟩

private lemma cut_color (x y a b : ℤ) (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1)
    (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
    (if a*b = x*y then 0 else 1 : ℕ) = if decide (x = a) = decide (y = b) then 0 else 1 := by
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> rcases ha with rfl|rfl <;>
    rcases hb with rfl|rfl <;> decide

private lemma switch_rows (L : Lift45) (many : #{i | L.p i = i} = 45) :
    ∃ D : V → ℤ, (∀ i, D i = 1 ∨ D i = -1) ∧
      ∀ i j b, L.B i b = 1 → L.B j b = 1 → edgeSign L i b * edgeSign L j b = D i * D j := by
  have s := base_srg L many
  choose t ht using shared L.B s
  let M := fun i j => edgeSign L i (t i j) * edgeSign L j (t i j)
  have unit (i b) (h : L.B i b = 1) := edge_unit L (h.trans_ne one_ne_zero)
  have pm (i j) : M i j = 1 ∨ M i j = -1 :=
    pm_mul (unit _ _ (ht i j).1) (unit _ _ (ht i j).2)
  have prod (i j b) (a : L.B i b = 1) (d : L.B j b = 1) : M i j = edgeSign L i b * edgeSign L j b :=
    same_product L many (ht i j).1 (ht i j).2 a d
  have sym (i j) : M i j = M j i := by
    rw [prod j i _ (ht i j).2 (ht i j).1,mul_comm]
  have diag (i) : M i i = 1 := sign_sq (unit _ _ (ht i i).1)
  let N := fun i => univ.filter fun b => L.B i b = 1
  have mem (i b) : i ∈ N b ↔ L.B i b = 1 := by simp [N,L.sym b i]
  have cuts (r) : ∃ A : RootCut r, A.f = mismatch M r := by
    refine ⟨⟨N,?_,s.2.2.2.1,?_,mismatch M r,?_,?_,?_,?_,?_⟩,rfl⟩
    · intro i b; simp [mem,L.sym b i]
    · intro i j ij
      rw [← s.2.2.2.2 i j ij]
      congr 1
      ext k
      simp [N]
    · intro i; simp [mismatch,diag,sign_sq (pm r i)]
    · intro j; simp [mismatch,diag]
    · intro i j; unfold mismatch; split <;> decide
    · intro b br i ib j jb
      have a := (mem_filter.mp br).2
      have x := (mem i b).mp ib
      have y := (mem j b).mp jb
      rw [mismatch,if_pos]
      rw [prod i j b x y,prod r i b a x,prod r j b a y,mul_mul_mul_comm,
        sign_sq (unit _ _ a),one_mul]
    · refine fun b => ⟨fun i => decide (M r i = edgeSign L i b),?_⟩
      intro i hi j hj
      have x := (mem i b).mp hi
      have y := (mem j b).mp hj
      rw [mismatch,prod i j b x y]
      exact cut_color _ _ _ _ (pm r i) (pm r j) (unit _ _ x) (unit _ _ y)
  obtain ⟨r,h⟩ := balanced_row M pm sym diag cuts
  exact ⟨M r,pm r,fun i j b x y => (prod i j b x y).symm.trans (h i j)⟩

theorem q11_case1_signing_dichotomy (L : Lift45) (many : #{i | L.p i = i} = 45) :
    ∃ D : V → ℤ, (∀ i, D i = 1 ∨ D i = -1) ∧
      ((∀ i j, edgeSign L i j = D i * (L.B i j : ℤ) * D j) ∨
       (∀ i j, edgeSign L i j = -(D i * (L.B i j : ℤ) * D j))) := by
  obtain ⟨D,pm,h⟩ := switch_rows L many
  have s := base_srg L many
  let T := fun i j => D i * edgeSign L i j * D j
  have sym (i j) : T i j = T j i := by unfold T; rw [edgeSign_symm L i j]; ring
  have col (i j b) (x : L.B i b = 1) (y : L.B j b = 1) : T i b = T j b := by
    have a := sign_sq (edge_unit L (x.trans_ne one_ne_zero))
    have z := h i j b x y
    have eq : D i * edgeSign L i b = D j * edgeSign L j b := by
      calc
        _ = D j * (D i * D j) * edgeSign L i b := by
          rw [mul_left_comm,sign_sq (pm j),mul_one]
        _ = _ := by rw [← z,mul_assoc,mul_right_comm (edgeSign L i b),a,one_mul]
    unfold T
    rw [eq]
  obtain ⟨b,hb,_⟩ := shared L.B s 0 0
  have u := pm_mul (pm_mul (pm 0) (edge_unit L (hb.trans_ne one_ne_zero))) (pm b)
  have eq (i j) : edgeSign L i j = T 0 b * (D i * (L.B i j : ℤ) * D j) := by
    have le := s.2.2.1 i j
    by_cases z : L.B i j = 0
    · simp [edgeSign,z]
    have x : L.B i j = 1 := by omega
    obtain ⟨t,a,d⟩ := shared L.B s i 0
    have e : T 0 b = T i j := by
      rw [sym 0 b,col b t 0 ((L.sym b 0).trans hb) ((L.sym t 0).trans d),sym t 0,
        col 0 i t d a,sym i t,col t j i ((L.sym t i).trans a) ((L.sym j i).trans x),sym j i]
    rw [e,x,Nat.cast_one,mul_one]
    unfold T
    calc
      _ = (D i * D i) * (D j * D j) * edgeSign L i j := by rw [sign_sq (pm i),sign_sq (pm j)]; ring
      _ = _ := by ring
  refine ⟨D,pm,?_⟩
  change T 0 b = 1 ∨ T 0 b = -1 at u
  rcases u with u|u
  · exact Or.inl fun i j => by rw [eq,u,one_mul]
  · exact Or.inr fun i j => by rw [eq,u,neg_one_mul]

private def Separates (B : V → V → ℕ) (c : V → V → F) : Prop :=
  ∀ i j, i ≠ j → ∀ u v, u ≠ v → B i u = 1 → B j u = 1 → B i v = 1 → B j v = 1 →
    c i u - c j u ≠ c i v - c j v

private lemma switched_labels (L : Lift45) (many : #{i | L.p i = i} = 45)
    (D : V → ℤ) (pm : ∀ i, D i = 1 ∨ D i = -1) (e : ℤ) (he : e = 1 ∨ e = -1)
    (signs : ∀ i j, L.B i j = 1 → edgeSign L i j = e * D i * D j) :
    ∃ c : V → V → F, (∀ i j, c i j = -(e : F) * c j i) ∧ Separates L.B c := by
  let c := fun i j => if L.B i j = 1 then (D j : F) * lab L i j 0 else 0
  have act (i j) (h : L.B i j = 1) (a : F) :
      (D j : F) * lab L i j a = (e : F) * (D i : F) * a + c i j := by
    have sq : (D j : F) * D j = 1 := by rw [← Int.cast_mul,sign_sq (pm j),Int.cast_one]
    rw [affine L (h.trans_ne one_ne_zero),signs i j h,Int.cast_mul,Int.cast_mul]
    simp only [c,if_pos h,mul_add]
    rw [← mul_assoc,mul_left_comm (D j : F),sq,mul_one]
  have rev (i j) (h : L.B i j = 1) (a : F) : lab L j i (lab L i j a) = a :=
    L.inverse i j (h.trans_ne one_ne_zero) a
  refine ⟨c,?_,?_⟩
  · intro i j
    by_cases h : L.B i j = 1
    · have k := (L.sym j i).trans h
      have z := act i j h (lab L j i 0)
      rw [rev j i k,mul_zero] at z
      rw [eq_neg_of_add_eq_zero_right z.symm]
      simp only [c,if_pos k]
      ring
    simp [c,← L.sym i j,h]
  intro i j ij u v uv a b d f eq
  have path (t) (x : L.B i t = 1) (y : L.B j t = 1) :
      c i t - c j t = (e : F) * D j * lab L t j (lab L i t 0) := by
    have z := act j t y (lab L t j (lab L i t 0))
    rw [rev t j ((L.sym t j).trans y)] at z
    apply sub_eq_iff_eq_add.mpr
    simpa only [c,if_pos x,if_pos y] using z
  rw [path u a b,path v d f] at eq
  have nz (x : ℤ) (hx : x = 1 ∨ x = -1) : (x : F) ≠ 0 := by
    rcases hx with rfl|rfl <;> decide
  have cancel := mul_left_cancel₀ (mul_ne_zero (nz e he) (nz (D j) (pm j))) eq
  have same : L.along i u j 0 = L.along i v j 0 := cancel
  obtain ⟨w,hw,shift⟩ := (q11_all_triangles_srg L many).2.2 i j ij |>.2 u v uv a b d f
  have z := shift 0
  rw [← same] at z
  exact hw (add_left_cancel ((add_zero _).trans z)).symm

private lemma triple_sum {R : Type} [AddCommMonoid R] (g : F → R)
    (zero : ∀ a b d : F, a ≠ b → a ≠ d → b ≠ d → g a + g b + g d = 0)
    {B : V → V → ℕ} (s : IsSRG45 B) {c : V → V → F} (sep : Separates B c)
    (i j : V) (ij : i ≠ j) :
    ∑ t with B i t = 1 ∧ B j t = 1, g (c i t - c j t) = 0 := by
  obtain ⟨a,b,d,ab,ad,bd,h⟩ := card_eq_three.mp (s.2.2.2.2 i j ij)
  have pick (x) (hx : x ∈ ({a,b,d} : Finset V)) : B i x = 1 ∧ B j x = 1 :=
    (mem_filter.mp (h.symm ▸ hx : x ∈ univ.filter fun t => B i t = 1 ∧ B j t = 1)).2
  obtain ⟨ai,aj⟩ := pick a (by simp)
  obtain ⟨bi,bj⟩ := pick b (by simp)
  obtain ⟨di,dj⟩ := pick d (by simp)
  rw [h,sum_insert (by simp [ab,ad]),sum_pair bd,← add_assoc]
  exact zero _ _ _ (sep i j ij a b ab ai aj bi bj) (sep i j ij a d ad ai aj di dj)
    (sep i j ij b d bd bi bj di dj)

/-- The three cube roots in the field of seven elements give a character
whose sum vanishes. The scalar 12 is a nonsquare in this field. -/
private def phase (x : F) : ZMod 7 := if x = 0 then 1 else if x = 1 then 2 else 4

theorem q11_case1_all_even_impossible (L : Lift45) (many : #{i | L.p i = i} = 45) :
    ¬ ∃ D : V → ℤ, (∀ i, D i = 1 ∨ D i = -1) ∧
      ∀ i j, edgeSign L i j = D i * (L.B i j : ℤ) * D j := by
  rintro ⟨D,pm,h⟩
  obtain ⟨c,rev,sep⟩ := switched_labels L many D pm 1 (Or.inl rfl)
    (fun i j x => by rw [h,x,Nat.cast_one,mul_one,one_mul])
  have s := base_srg L many
  let W : Matrix V V (ZMod 7) := Matrix.of fun i j => if L.B i j = 1 then phase (c i j) else 0
  apply odd_square_obstruction (12 : ZMod 7) (by decide) W
  intro i j
  have eq : ∑ k, W i k * W k j =
      ∑ k with L.B i k = 1 ∧ L.B j k = 1, phase (c i k - c j k) := by
    have mul : ∀ a b : F, phase a * phase (-b) = phase (a - b) := by decide
    rw [sum_filter]
    refine sum_congr rfl fun k _ => ?_
    simp only [W,Matrix.of_apply,L.sym k j,rev k j,Int.cast_one,neg_one_mul]
    by_cases x : L.B i k = 1 <;> by_cases y : L.B j k = 1 <;> simp [x,y,mul]
  rw [eq]
  split
  · subst j
    simp [phase,s.2.2.2.1]
  · exact triple_sum phase (by decide) s sep i j ‹_›

theorem q11_case1_reflection_f3_reduction (L : Lift45) (many : #{i | L.p i = i} = 45) :
    IsSRG45 L.B ∧ HasReflectionF3Lift L.B := by
  obtain ⟨D,pm,h|h⟩ := q11_case1_signing_dichotomy L many
  · exact (q11_case1_all_even_impossible L many ⟨D,pm,h⟩).elim
  obtain ⟨c,rev,sep⟩ := switched_labels L many D pm (-1) (Or.inr rfl)
    (fun i j x => by rw [h,x,Nat.cast_one,mul_one,neg_one_mul,neg_mul])
  exact ⟨base_srg L many,c,fun i j => by simpa using rev i j,sep⟩

private lemma linear_zero {B : V → V → ℕ} (s : IsSRG45 B) {c : V → V → F}
    (sep : Separates B c) (i j : V) (ij : i ≠ j) :
    ∑ t with B i t = 1 ∧ B j t = 1, (c i t - c j t) = 0 :=
  triple_sum id (by decide) s sep i j ij

theorem q11_case1_f3_linear_dual_sound (B : V → V → ℕ) (s : IsSRG45 B)
    (i j u v : V) (ij : i ≠ j) (uv : u ≠ v)
    (iu : B i u = 1) (ju : B j u = 1) (iv : B i v = 1) (jv : B j v = 1)
    (y : V → V → F) (diag : ∀ p, y p p = 0)
    (dual : ∀ c : V → V → F, (∀ p q, c p q = c q p) →
      ∑ p, ∑ q, y p q * (∑ t with B p t = 1 ∧ B q t = 1, (c p t - c q t)) =
        (c i u - c j u) - (c i v - c j v)) :
    ¬ HasReflectionF3Lift B := by
  rintro ⟨c,sym,sep⟩
  apply sep i j ij u v uv iu ju iv jv
  apply sub_eq_zero.mp
  rw [← dual c sym]
  refine sum_eq_zero fun p _ => sum_eq_zero fun q _ => ?_
  by_cases pq : p = q
  · simp [pq,diag]
  rw [linear_zero s sep p q pq,mul_zero]

theorem q11_case1_f3_quad_dual_sound (B : V → V → ℕ) (s : IsSRG45 B)
    (u v : V → V → V) (pick : ∀ i j, i ≠ j → u i j ≠ v i j ∧
      B i (u i j) = 1 ∧ B j (u i j) = 1 ∧ B i (v i j) = 1 ∧ B j (v i j) = 1)
    (z : V → V → F) (diag : ∀ i, z i i = 0) (total : ∑ i, ∑ j, z i j = 1)
    (dual : ∀ c : V → V → F, (∀ p q, c p q = c q p) →
      (∀ p q, p ≠ q → ∑ t with B p t = 1 ∧ B q t = 1, (c p t - c q t) = 0) →
      ∑ i, ∑ j, z i j * ((c i (u i j) - c j (u i j)) - (c i (v i j) - c j (v i j))) ^ 2 = 0) :
    ¬ HasReflectionF3Lift B := by
  rintro ⟨c,sym,sep⟩
  apply one_ne_zero (α := F)
  rw [← total,← dual c sym (linear_zero s sep)]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases ij : i = j
  · simp [ij,diag]
  obtain ⟨ne,a,b,d,e⟩ := pick i j ij
  have sq : ∀ x y : F, x ≠ y → (x - y)^2 = 1 := by decide
  rw [sq _ _ (sep i j ij _ _ ne a b d e),mul_one]

open private Q11.Lift45.anchor Q11.Lift45.decomp Q11.Lift45.rep_ne from C4Q11DeepObstructions

private lemma fixed_clique (L : Lift45) (five : #{i | L.p i = i} = 5)
    (g : V → V) (four : ∀ x, L.p x = x → #{i ∈ L.reps | g i = x} = 4)
    (anchor : ∀ i ∈ L.reps, ∀ x, L.p x = x → L.B i x = if g i = x then 1 else 0)
    (x : V) (hx : L.p x = x) (y : V) (hy : L.p y = y) :
    L.B x y = if x = y then 0 else 1 := by
  let X := univ.filter fun t => L.p t = t
  have mx : x ∈ X := mem_filter.mpr ⟨mem_univ _,hx⟩
  have row := L.degree x
  rw [Q11.Lift45.decomp L] at row
  have pair (t) (ht : t ∈ L.reps) :
      L.B x t + L.B x (L.p t) = 2 * (if g t = x then 1 else 0) := by
    rw [← L.commute,hx,L.sym x t,anchor t ht x hx,two_mul]
  rw [sum_congr rfl pair,← mul_sum,sum_boole,Nat.cast_id,four x hx,
    ← sum_erase_add X _ mx,L.diag] at row
  have le (t) (_ : t ∈ X.erase x) : L.B x t ≤ 1 := by
    have d := L.doubleCount x
    rw [if_pos hx] at d
    have z : L.B x t ≠ 2 := fun w =>
      (card_pos.mpr ⟨t,mem_filter.mpr ⟨mem_univ _,w⟩⟩).ne' d
    have := L.bound x t
    omega
  split
  · subst y; exact L.diag x
  rename_i ne
  exact (sum_eq_sum_iff_of_le le).mp (by
    rw [sum_const,card_erase_of_mem mx,show #X = 5 from five,smul_eq_mul]; omega)
      y (mem_erase.mpr ⟨Ne.symm ne,mem_filter.mpr ⟨mem_univ _,hy⟩⟩)

private lemma quotient_sum (L : Lift45) (five : #{i | L.p i = i} = 5)
    (g : V → V) (four : ∀ x, L.p x = x → #{i ∈ L.reps | g i = x} = 4)
    (fixed : ∀ i ∈ L.reps, L.p (g i) = g i ∧ L.B i (g i) = 1)
    (i : V) (hi : i ∈ L.reps) (x : V) (hx : L.p x = x) :
    (∑ t ∈ L.reps with g t = x, L.H i t) = 2 + (if g i = x then 1 else 0) := by
  obtain ⟨a,ha⟩ := Q11.Lift45.anchor L
  have anchor (j) (hj : j ∈ L.reps) (y) (hy : L.p y = y) :
      L.B j y = if g j = y then 1 else 0 := by
    have e := (ha j hj).2 (g j) (fixed j hj).1
    rw [(fixed j hj).2] at e
    split at e
    · rw [← ‹a j = g j›]; exact (ha j hj).2 y hy
    · contradiction
  have ix : i ≠ x := fun e => Q11.Lift45.rep_ne L hi (by rw [e,hx])
  have pix : L.p i ≠ x := fun e => ix (by rw [← L.invol i,e,hx])
  have sq := L.square i x
  rw [if_neg pix,if_neg ix,Q11.Lift45.decomp L] at sq
  have pair (t) (ht : t ∈ L.reps) :
      L.B i t * L.B t x + L.B i (L.p t) * L.B (L.p t) x =
        if g t = x then L.H i t else 0 := by
    rw [L.commute,hx,anchor t ht x hx]
    split <;> simp [Lift45.H]
  let X := univ.filter fun t => L.p t = t
  have one (y) (hy : y ∈ X) :
      L.B i y * L.B y x = if g i = y then L.B y x else 0 := by
    rw [anchor i hi y (mem_filter.mp hy).2]
    split <;> simp
  rw [sum_congr rfl pair,← sum_filter,sum_congr rfl one,
    sum_ite_eq_of_mem X _ (fun y => L.B y x) (mem_filter.mpr ⟨mem_univ _,(fixed i hi).1⟩),
    fixed_clique L five g four anchor _ (fixed i hi).1 x hx] at sq
  split_ifs at * <;> omega

private structure LineGram (s : Finset V) where
  G : V → V → ℤ
  size : #s = 20
  sym : ∀ i ∈ s, ∀ j ∈ s, G i j = G j i
  diag : ∀ i ∈ s, G i i = 3
  entries : ∀ i ∈ s, ∀ j ∈ s, G i j = 3 ∨ G i j = -3 ∨ G i j = 1 ∨ G i j = -1
  square : ∀ i ∈ s, ∀ j ∈ s, ∑ t ∈ s, G i t * G t j = 12 * G i j

private def gramEntry (H P : V → V → ℤ) (i j : V) :=
  (if i = j then 6 else 0) + (2 * H i j - 2 * P i j - 1)

private lemma gram_square (s : Finset V) (size : #s = 20) (H P : V → V → ℤ)
    (hs : ∀ i ∈ s, ∀ j ∈ s, H i j = H j i) (ps : ∀ i j, P i j = P j i)
    (hr : ∀ i ∈ s, ∑ t ∈ s, H i t = 11) (pr : ∀ i ∈ s, ∑ t ∈ s, P i t = 4)
    (hh : ∀ i ∈ s, ∀ j ∈ s, (∑ t ∈ s, H i t * H t j) + 2 * P i j =
      6 + if i = j then 9 else 0)
    (hp : ∀ i ∈ s, ∀ j ∈ s, ∑ t ∈ s, H i t * P t j = 2 + P i j)
    (pp : ∀ i ∈ s, ∀ j ∈ s, ∑ t ∈ s, P i t * P t j = 4 * P i j)
    (i : V) (hi : i ∈ s) (j : V) (hj : j ∈ s) :
    ∑ t ∈ s, gramEntry H P i t * gramEntry H P t j = 12 * gramEntry H P i j := by
  let A := fun i j => 2 * H i j - 2 * P i j - 1
  have sq : ∑ t ∈ s, A i t * A t j = if i = j then 36 else 0 := by
    have term (t) (ht : t ∈ s) : A i t * A t j =
        4 * (H i t * H t j) - 4 * (H i t * P t j) - 4 * (H j t * P t i) +
        4 * (P i t * P t j) - 2 * H i t - 2 * H j t + 2 * P i t + 2 * P j t + 1 := by
      unfold A
      rw [hs j hj t ht,ps t i,ps j t]
      ring
    rw [sum_congr rfl term]
    simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,hr i hi,hr j hj,pr i hi,pr j hj,
      hp i hi j hj,hp j hj i hi,pp i hi j hj,ps j i,sum_const,size,nsmul_eq_mul]
    have eq := hh i hi j hj
    split_ifs at * <;> omega
  have term (t) (_ : t ∈ s) : gramEntry H P i t * gramEntry H P t j =
      (if i = t then 6 * gramEntry H P t j else 0) +
      (if t = j then 6 * A i t else 0) + A i t * A t j := by
    unfold gramEntry A
    split_ifs <;> ring
  rw [sum_congr rfl term,sum_add_distrib,sum_add_distrib,
    sum_ite_eq_of_mem _ _ _ hi,sum_ite_eq_of_mem' _ _ _ hj,sq]
  unfold gramEntry A
  split <;> ring

private lemma lift_gram (L : Lift45) (five : #{i | L.p i = i} = 5)
    (g : V → V) (four : ∀ x, L.p x = x → #{i ∈ L.reps | g i = x} = 4)
    (fixed : ∀ i ∈ L.reps, L.p (g i) = g i)
    (absH : ∀ i ∈ L.reps, ∀ j ∈ L.reps, (L.H i j : ℤ) = |L.signed i j|)
    (sq : ∀ i ∈ L.reps, ∀ j ∈ L.reps,
      (∑ t ∈ L.reps, L.H i t * L.H t j) + (if g i = g j then 2 else 0) =
        6 + if i = j then 9 else 0)
    (quotient : ∀ i ∈ L.reps, ∀ x, L.p x = x →
      (∑ t ∈ L.reps with g t = x, L.H i t) = 2 + (if g i = x then 1 else 0)) :
    Nonempty (LineGram L.reps) := by
  obtain ⟨size,data⟩ := q11_signed_twenty L five
  let H := fun i j => (L.H i j : ℤ)
  let P := fun i j => if g i = g j then (1 : ℤ) else 0
  have hs (i) (hi : i ∈ L.reps) (j) (hj : j ∈ L.reps) : H i j = H j i := by
    unfold H
    rw [absH i hi j hj,absH j hj i hi,((data i hi).2.2 j hj).1]
  have ps (i j) : P i j = P j i := by simp [P,eq_comm]
  have hr (i) (hi : i ∈ L.reps) : ∑ t ∈ L.reps, H i t = 11 := by
    rw [sum_congr rfl (absH i hi)]
    exact (data i hi).2.1
  have pr (i) (hi : i ∈ L.reps) : ∑ t ∈ L.reps, P i t = 4 := by
    unfold P
    simp_rw [show ∀ t, g i = g t ↔ g t = g i from fun _ => eq_comm]
    rw [sum_boole,four _ (fixed i hi)]
    rfl
  refine ⟨⟨gramEntry H P,size,?_,?_,?_,gram_square L.reps size H P hs ps hr pr ?_ ?_ ?_⟩⟩
  · intro i hi j hj
    rw [gramEntry,gramEntry,hs i hi j hj,ps i j]
    simp [eq_comm]
  · intro i hi
    norm_num [gramEntry,P,H,absH i hi i hi,(data i hi).1]
  · intro i hi j hj
    by_cases ij : i = j
    · subst j; norm_num [gramEntry,P,H,absH i hi i hi,(data i hi).1]
    have le : H i j ≤ 2 := by
      unfold H
      rw [absH i hi j hj,abs_le]
      unfold Lift45.signed
      have := L.bound i j
      have := L.bound i (L.p j)
      omega
    have lo : 0 ≤ H i j := Int.natCast_nonneg _
    rw [gramEntry,if_neg ij]
    unfold P
    split <;> omega
  · intro i hi j hj
    have e := congrArg (Nat.cast : ℕ → ℤ) (sq i hi j hj)
    unfold H P
    push_cast at e
    split_ifs at * <;> omega
  · intro i hi j hj
    have eq := congrArg (Nat.cast : ℕ → ℤ) (quotient i hi (g j) (fixed j hj))
    unfold H P
    simp only [mul_ite,mul_one,mul_zero,← sum_filter,← Nat.cast_sum]
    split_ifs at * <;> omega
  · intro i hi j hj
    have term (t) (_ : t ∈ L.reps) : P i t * P t j = P i t * P i j := by
      unfold P
      by_cases it : g i = g t
      · rw [it]
      simp [it]
    rw [sum_congr rfl term,← sum_mul,pr i hi]

namespace LineGram
variable {s : Finset V} (A : LineGram s)

/-- The squared row length is 36. Among the nineteen off-diagonal
entries exactly one contributes nine and the others each contribute one. -/
private lemma partner (i : V) :
    ∃ j, i ∈ s → j ∈ s ∧ j ≠ i ∧ (A.G i j = 3 ∨ A.G i j = -3) ∧
      ∀ k ∈ s, k ≠ i → (A.G i k = 3 ∨ A.G i k = -3) → k = j := by
  by_cases hi : i ∈ s
  · let T := (s.erase i).filter fun t => A.G i t = 3 ∨ A.G i t = -3
    have card : #T = 1 := by
      have e := A.square i hi i hi
      have term (t) (ht : t ∈ s.erase i) :
          A.G i t * A.G t i = 1 + 8 * (if A.G i t = 3 ∨ A.G i t = -3 then 1 else 0) := by
        have h := (mem_erase.mp ht).2
        rw [A.sym t h i hi]
        rcases A.entries i hi t h with a|a|a|a <;> rw [a] <;> decide
      rw [← sum_erase_add _ _ hi,A.diag i hi,sum_congr rfl term,sum_add_distrib,
        ← mul_sum,sum_boole,sum_const,nsmul_eq_mul,card_erase_of_mem hi,A.size] at e
      unfold T
      omega
    obtain ⟨j,hj⟩ := card_eq_one.mp card
    have mem : j ∈ T := by simp [hj]
    obtain ⟨m,z⟩ := mem_filter.mp mem
    exact ⟨j,fun _ => ⟨(mem_erase.mp m).2,(mem_erase.mp m).1,z,fun k hk ne h =>
      eq_of_mem_singleton (hj ▸ (show k ∈ T from mem_filter.mpr ⟨mem_erase.mpr ⟨ne,hk⟩,h⟩))⟩⟩
  exact ⟨i,fun h => (hi h).elim⟩

private lemma parallel_rows {i j : V} (hi : i ∈ s) (hj : j ∈ s)
    (line : A.G i j = 3 ∨ A.G i j = -3) :
    ∃ e : ℤ, e * e = 1 ∧ ∀ t ∈ s, A.G i t = e * A.G j t := by
  obtain ⟨e,unit,h⟩ : ∃ e : ℤ, e * e = 1 ∧ A.G i j = 3 * e := by
    rcases line with h|h
    · exact ⟨1,rfl,by rw [h]; decide⟩
    exact ⟨-1,rfl,by rw [h]; decide⟩
  have term (t) (ht : t ∈ s) :
      (A.G i t - e * A.G j t)^2 =
        A.G i t * A.G t i - 2*e*(A.G i t * A.G t j) + A.G j t * A.G t j := by
    rw [A.sym t ht i hi,A.sym t ht j hj,sub_sq,mul_pow,show e^2 = 1 by rw [pow_two,unit]]
    ring
  have eq : ∑ t ∈ s, (A.G i t - e * A.G j t)^2 = 0 := by
    rw [sum_congr rfl term,sum_add_distrib,sum_sub_distrib,← mul_sum,
      A.square i hi i hi,A.square i hi j hj,A.square j hj j hj,A.diag i hi,A.diag j hj,h]
    nlinarith
  exact ⟨e,unit,fun t ht => sub_eq_zero.mp (sq_eq_zero_iff.mp
    ((sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp eq t ht))⟩

private lemma ten_lines :
    ∃ R : Finset V, R ⊆ s ∧ #R = 10 ∧
      (∀ i ∈ R, ∀ j ∈ R, i ≠ j → A.G i j = 1 ∨ A.G i j = -1) ∧
      ∀ i ∈ R, ∀ j ∈ R, ∑ t ∈ R, A.G i t * A.G t j = 6 * A.G i j := by
  choose p hp using A.partner
  have invol (i) (hi : i ∈ s) : p (p i) = i := by
    obtain ⟨m,ne,line,_⟩ := hp i hi
    apply ((hp _ m).2.2.2 i hi ne.symm _).symm
    rw [A.sym _ m i hi]
    exact line
  let R := s.filter fun t => t < p t
  have sub : R ⊆ s := filter_subset _ _
  have half (f : V → ℤ) (same : ∀ i ∈ R, f (p i) = f i) :
      ∑ i ∈ s, f i = 2 * ∑ i ∈ R, f i := by
    rw [← sum_filter_add_sum_filter_not s (fun i => i < p i),two_mul]
    congr 1
    symm
    refine sum_bij' (fun i _ => p i) (fun i _ => p i) ?_ ?_
      (fun i hi => invol i (sub hi)) (fun i hi => invol i (mem_filter.mp hi).1)
      (fun i hi => (same i hi).symm)
    · intro i hi
      obtain ⟨m,lt⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨(hp i m).1,by rw [invol i m]; exact lt.not_gt⟩
    intro i hi
    obtain ⟨m,lt⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨(hp i m).1,by rw [invol i m]; exact lt_of_le_of_ne (le_of_not_gt lt) (hp i m).2.1⟩
  refine ⟨R,sub,?_,?_,?_⟩
  · have eq := half (fun _ => 1) (fun _ _ => rfl)
    rw [sum_const,sum_const,A.size,nsmul_eq_mul,nsmul_eq_mul] at eq
    omega
  · intro i hi j hj ne
    have notLine : ¬ (A.G i j = 3 ∨ A.G i j = -3) := by
      intro line
      have e := (hp i (sub hi)).2.2.2 j (sub hj) ne.symm line
      have gt := (mem_filter.mp hj).2
      rw [e,invol i (sub hi)] at gt
      exact (mem_filter.mp hi).2.not_gt gt
    rcases A.entries i (sub hi) j (sub hj) with a|a|a
    · exact (notLine (.inl a)).elim
    · exact (notLine (.inr a)).elim
    exact a
  intro i hi j hj
  have eq := half (fun t => A.G i t * A.G t j) (by
    intro t ht
    obtain ⟨m,_,line,_⟩ := hp t (sub ht)
    obtain ⟨e,unit,h⟩ := A.parallel_rows (sub ht) m line
    rw [A.sym i (sub hi) t (sub ht),A.sym i (sub hi) _ m,h i (sub hi),h j (sub hj),
      mul_mul_mul_comm e,unit,one_mul])
  rw [A.square i (sub hi) j (sub hj)] at eq
  omega

include A in
private lemma seidel :
    ∃ C : Fin 10 → Fin 10 → ℤ, (∀ u v, C u v = C v u) ∧ (∀ u, C u u = 0) ∧
      (∀ u v, u ≠ v → C u v = 1 ∨ C u v = -1) ∧
      ∀ u v, ∑ w, C u w * C w v = if u = v then 9 else 0 := by
  obtain ⟨R,sub,sz,off,sq⟩ := A.ten_lines
  let e := (equivFinOfCardEq sz).symm
  let a := fun u => (e u).val
  have mem (u) : a u ∈ R := (e u).property
  let C := fun u v => A.G (a u) (a v) - (if u = v then 3 else 0)
  refine ⟨C,?_,?_,?_,?_⟩
  · intro u v
    unfold C
    rw [A.sym _ (sub (mem u)) _ (sub (mem v))]
    simp [eq_comm]
  · intro u
    simp [C,A.diag _ (sub (mem u))]
  · intro u v ne
    have h := off _ (mem u) _ (mem v) (fun eq => ne (e.injective (Subtype.ext eq)))
    simpa [C,ne] using h
  intro u v
  have eq : ∑ w, A.G (a u) (a w) * A.G (a w) (a v) = 6 * A.G (a u) (a v) := by
    let f := fun t => A.G (a u) t * A.G t (a v)
    exact (e.sum_comp (fun t => f t.val)).trans
      ((sum_coe_sort R f).trans (sq _ (mem u) _ (mem v)))
  have term (w) (_ : w ∈ (univ : Finset (Fin 10))) : C u w * C w v =
      A.G (a u) (a w) * A.G (a w) (a v) -
        (if u = w then 3 * C w v else 0) - (if w = v then 3 * A.G (a u) (a w) else 0) := by
    unfold C
    split_ifs <;> ring
  rw [sum_congr rfl term,sum_sub_distrib,sum_sub_distrib,eq,
    sum_ite_eq_of_mem _ _ _ (mem_univ u),sum_ite_eq_of_mem' _ _ _ (mem_univ v)]
  unfold C
  split <;> ring

end LineGram

theorem q11_case2_gram_seidel_ten (L : Lift45) (five : #{i | L.p i = i} = 5) :
    (∃ g : V → V, (∀ x, L.p x = x → #{i ∈ L.reps | g i = x} = 4) ∧
      ∀ i ∈ L.reps, L.p (g i) = g i ∧ L.B i (g i) = 1 ∧
        ∀ x, L.p x = x →
          (∑ t ∈ L.reps with g t = x, L.H i t) = 2 + (if g i = x then 1 else 0)) ∧
    ∃ C : Fin 10 → Fin 10 → ℤ, (∀ u v, C u v = C v u) ∧ (∀ u, C u u = 0) ∧
      (∀ u v, u ≠ v → C u v = 1 ∨ C u v = -1) ∧
      ∀ u v, ∑ w, C u w * C w v = if u = v then 9 else 0 := by
  obtain ⟨g,four,h⟩ := q11_signed_groups L five
  have quot := quotient_sum L five g four (fun i hi => ⟨(h i hi).1,(h i hi).2.1⟩)
  obtain ⟨A⟩ := lift_gram L five g four (fun i hi => (h i hi).1)
    (fun i hi j hj => ((h i hi).2.2 j hj).1) (fun i hi j hj => ((h i hi).2.2 j hj).2) quot
  exact ⟨⟨g,four,fun i hi => ⟨(h i hi).1,(h i hi).2.1,quot i hi⟩⟩,A.seidel⟩

local notation "I" => Fin 20
local notation "K" => ZMod 2

/-- Write a signing as H - 2X over the integers. Reduction of X modulo
two retains just the negative single entries. -/
private lemma mod_four_entry (H : I → I → ℕ) (S X : I → I → ℤ)
    (diff : ∀ i j, S i j = (H i j : ℤ) - 2 * X i j)
    (i j : I) (r : ℕ) (rhs : 2 * r = ∑ k, H i k * H k j)
    (orth : ∑ k, S i k * S k j = 0) :
    ∑ k, ((H i k : K) * (X k j : K) + (X i k : K) * (H k j : K)) = (r : K) := by
  have term (k) (_ : k ∈ (univ : Finset I)) : S i k * S k j =
      (H i k : ℤ) * H k j - 2 * ((H i k : ℤ) * X k j + X i k * H k j) +
      4 * (X i k * X k j) := by
    rw [diff,diff]; ring
  have z := congrArg (Nat.cast : ℕ → ℤ) rhs
  push_cast at z
  rw [sum_congr rfl term,sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum,← z] at orth
  have e : (∑ k, ((H i k : ℤ) * X k j + X i k * H k j)) =
      (r : ℤ) + 2 * ∑ k, X i k * X k j := by omega
  have m := congrArg (Int.cast : ℤ → K) e
  push_cast at m
  simpa only [show (2 : K) = 0 by decide,zero_mul,add_zero] using m

theorem q11_case2_mod4_sound (H : I → I → ℕ)
    (sym : ∀ i j, H i j = H j i) (bound : ∀ i j, H i j ≤ 2) (_diag : ∀ i, H i i = 0)
    (_even : ∀ i j, i ≠ j → Even (∑ k, H i k * H k j))
    (w : I → I → K) (upper : ∀ i j, i ≥ j → w i j = 0)
    (rhs : I → I → ℕ) (exactHalf : ∀ i j, i ≠ j → 2 * rhs i j = ∑ k, H i k * H k j)
    (dual : ∀ x : I → I → K, (∀ i j, x i j = x j i) → (∀ i j, H i j ≠ 1 → x i j = 0) →
      ∑ i, ∑ j, w i j * (∑ k, ((H i k : K) * x k j + x i k * (H k j : K))) = 0)
    (odd : ∑ i, ∑ j, w i j * (rhs i j : K) = 1) :
    ¬ ∃ S : I → I → ℤ, (∀ i j, S i j = S j i) ∧ (∀ i j, |S i j| = (H i j : ℤ)) ∧
        ∀ i j, ∑ k, S i k * S k j = if i = j then 13 else 0 := by
  rintro ⟨S,ss,absH,sq⟩
  let X := fun i j => if S i j < 0 then (H i j : ℤ) else 0
  have diff (i j) : S i j = (H i j : ℤ) - 2 * X i j := by
    have e := absH i j
    unfold X
    split
    · rename_i h
      rw [abs_of_neg h] at e
      omega
    · rename_i h
      rw [abs_of_nonneg (le_of_not_gt h)] at e
      omega
  let x := fun i j => (X i j : K)
  have xs (i j) : x i j = x j i := by simp only [x,X,ss i j,sym i j]
  have support (i j) (ne : H i j ≠ 1) : x i j = 0 := by
    have le := bound i j
    have cases : H i j = 0 ∨ H i j = 2 := by omega
    unfold x X
    split
    · rcases cases with h|h <;> rw [h] <;> decide
    · exact Int.cast_zero
  apply zero_ne_one (α := K)
  rw [← dual x xs support,← odd]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases ij : i = j
  · subst j; rw [upper i i le_rfl,zero_mul,zero_mul]
  exact congrArg (w i j * ·) (mod_four_entry H S X diff i j _ (exactHalf i j ij)
    (by rw [sq,if_neg ij]))

theorem q11_case2_mod8_sound (H : I → I → ℕ) (_sym : ∀ i j, H i j = H j i)
    (w : I → I → K) (_upper : ∀ i j, i ≥ j → w i j = 0)
    (dual : ∀ S : I → I → ℤ, (∀ i j, S i j = S j i) → (∀ i j, |S i j| = (H i j : ℤ)) →
      ∀ q : I → I → ℤ, (∀ i j, i ≠ j → 4 * q i j = ∑ k, S i k * S k j) →
        ∑ i, ∑ j, w i j * (q i j : K) = 1) :
    ¬ ∃ S : I → I → ℤ, (∀ i j, S i j = S j i) ∧ (∀ i j, |S i j| = (H i j : ℤ)) ∧
        ∀ i j, ∑ k, S i k * S k j = if i = j then 13 else 0 := by
  rintro ⟨S,ss,absH,sq⟩
  have h := dual S ss absH (fun _ _ => 0) (fun i j ne => by rw [sq,if_neg ne,mul_zero])
  simp at h

theorem q11_conditional_ramsey_closure
    (hCase2 : ∀ L : Lift45, #{i | L.p i = i} ≠ 5)
    (hNoSRG45ReflectionLift : ∀ B : V → V → ℕ, IsSRG45 B → ¬ HasReflectionF3Lift B) :
    C4BookGraph 135 111 → False := by
  intro G
  obtain ⟨L⟩ := q11_iff_triple_lift.mp ⟨G⟩
  obtain ⟨s,h⟩ := q11_case1_reflection_f3_reduction L (L.fixedCount.resolve_left (hCase2 L))
  exact hNoSRG45ReflectionLift L.B s h

end
