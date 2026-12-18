with Ada.Text_IO;
with Euclidean_Division;

procedure Main is
   Q, R : Natural;
begin
   Euclidean_Division.Divide (17, 5, Q, R);

   Ada.Text_IO.Put_Line
     ("Quotient: " & Q'Image);

   Ada.Text_IO.Put_Line
     ("Remainder: " & R'Image);
end Main;