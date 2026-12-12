import InverseCM.Green

namespace InverseCM
universe u
variable {S : Type u} [Semigroup S] (C : Inverse S)

/-- Uniqueness of the mutual inverse. -/
theorem back_unique {x y : S} (hx : x*y*x=x) (hy : y*x*y=y) : back C x = y := by
  have h : tgt C x = x*y := tgt_eq C hx ⟨y,rfl⟩
  have k : src C x = y*x := src_eq C (by rw [← mul_assoc,hx]) ⟨y,rfl⟩
  calc
    _ = back C x * tgt C x := by rw [← src_back,mul_src]
    _ = src C x * y := by rw [h,← mul_assoc]; rfl
    _ = y := by rw [k,hy]

/-- Equality of D-classes in terms of right and left divisibility. -/
theorem dc_eq_iff (x y : S) :
    dc C x = dc C y ↔ ∃ z a b c d : S, x*a=z ∧ z*b=x ∧ c*z=y ∧ d*y=z := by
  constructor
  · intro h
    obtain ⟨z,ht,hs⟩ := bridge C h
    refine ⟨z,back C x*z,back C z*x,y*back C z,z*back C y,?_,?_,?_,?_⟩
    · rw [← mul_assoc]
      change tgt C x * z = z
      rw [← ht,tgt_mul]
    · rw [← mul_assoc]
      change tgt C z * x = x
      rw [ht,tgt_mul]
    · rw [mul_assoc]
      change y * src C z = y
      rw [hs,mul_src]
    · rw [mul_assoc]
      change z * src C y = z
      rw [← hs,mul_src]
  · rintro ⟨z,a,b,c,d,xa,zb,cz,dy⟩
    have ht : tgt C z = tgt C x := by
      apply tgt_eq C
      · rw [← xa,← mul_assoc,tgt_mul]
      · exact ⟨b * back C x,by rw [← mul_assoc,zb]; rfl⟩
    have hs : src C z = src C y := by
      apply src_eq C
      · rw [← dy,mul_assoc,mul_src]
      · exact ⟨back C y*c,by rw [mul_assoc,cz]; rfl⟩
    exact (dc_of_tgt C ht).symm.trans (dc_of_src C hs)

/-- Comparison of D-classes is exactly the two-sided ideal preorder. -/
theorem dc_le_iff (x y : S) : dc C x ≤ dc C y ↔ ∃ a b : S, x=a*y*b := by
  constructor
  · intro h
    obtain ⟨e,he,hd,hy⟩ := below_src C h
    obtain ⟨z,ht,hs⟩ := bridge C hd.symm
    have ze : z*e=z := by rw [← (hs.trans (src_of_idem C he)),mul_src]
    refine ⟨z*back C y,e*(back C z*x),?_⟩
    rw [mul_assoc z]
    change x = z * src C y * (e * (back C z*x))
    rw [mul_assoc,← mul_assoc (src C y),hy,← mul_assoc,ze,← mul_assoc]
    change x = tgt C z * x
    rw [ht,tgt_mul]
  · rintro ⟨a,b,rfl⟩
    exact le_trans (dc_mul_left C _ _) (dc_mul_right C _ _)

def rightIdeal (x : S) : Set S := Set.range fun a => x*a
def leftIdeal (x : S) : Set S := Set.range fun a => a*x
def twoSidedIdeal (x : S) : Set S := {z | ∃ a b : S, z=a*x*b}

/-- D is the relational product of equality of principal right ideals
and equality of principal left ideals. -/
theorem dc_eq_ideals (x y : S) :
    dc C x = dc C y ↔ ∃ z : S, rightIdeal x = rightIdeal z ∧ leftIdeal z = leftIdeal y := by
  rw [dc_eq_iff]
  constructor
  · rintro ⟨z,a,b,c,d,xa,zb,cz,dy⟩
    refine ⟨z,Set.Subset.antisymm ?_ ?_,Set.Subset.antisymm ?_ ?_⟩
    · rintro _ ⟨w,rfl⟩
      exact ⟨b*w,by change z*(b*w) = x*w; rw [← mul_assoc,zb]⟩
    · rintro _ ⟨w,rfl⟩
      exact ⟨a*w,by change x*(a*w) = z*w; rw [← mul_assoc,xa]⟩
    · rintro _ ⟨w,rfl⟩
      exact ⟨w*d,by change w*d*y = w*z; rw [mul_assoc,dy]⟩
    · rintro _ ⟨w,rfl⟩
      exact ⟨w*c,by change w*c*z = w*y; rw [mul_assoc,cz]⟩
  · rintro ⟨z,hr,hl⟩
    have a : z ∈ rightIdeal x := by rw [hr]; exact ⟨src C z,mul_src C z⟩
    have b : x ∈ rightIdeal z := by rw [← hr]; exact ⟨src C x,mul_src C x⟩
    have c : y ∈ leftIdeal z := by rw [hl]; exact ⟨tgt C y,tgt_mul C y⟩
    have d : z ∈ leftIdeal y := by rw [← hl]; exact ⟨tgt C z,tgt_mul C z⟩
    obtain ⟨a,ha⟩ := a
    obtain ⟨b,hb⟩ := b
    obtain ⟨c,hc⟩ := c
    obtain ⟨d,hd⟩ := d
    exact ⟨z,a,b,c,d,ha,hb,hc,hd⟩

/-- Principal two-sided ideal inclusion, with the order as used in the
classification. In a regular semigroup each element belongs to its ideal. -/
theorem dc_le_ideals (x y : S) :
    dc C x ≤ dc C y ↔ twoSidedIdeal x ⊆ twoSidedIdeal y := by
  constructor
  · intro h z hz
    exact (dc_le_iff C z y).mp (le_trans ((dc_le_iff C z x).mpr hz) h)
  · intro h
    exact (dc_le_iff C x y).mpr (h ((dc_le_iff C x x).mp le_rfl))

end InverseCM
